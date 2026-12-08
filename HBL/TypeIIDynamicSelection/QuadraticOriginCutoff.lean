import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic

/-! Smooth approximations to tests with zero Dirichlet trace at the origin. -/
noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace HBL.TypeIIDynamicSelection.QuadraticOriginCutoff

def step (x : ℝ) := Real.smoothTransition (x-1)
private theorem sm : ContDiff ℝ ∞ step := Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const)
private theorem flat {y : ℝ} (hy : 2≤y) : step y=1 :=
  Real.smoothTransition.one_of_one_le (by linarith)
private theorem tiny {y : ℝ} (hy : y≤1) : step y=0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)
private theorem ampl (y : ℝ) : |step y| ≤ 1 := by
  unfold step
  rw [abs_of_nonneg (Real.smoothTransition.nonneg _)]
  exact Real.smoothTransition.le_one _

def truncated (n : ℕ) (φ : ℝ → ℝ) (r : ℝ) := step (((n:ℝ)+1)*r)*φ r

theorem admissible (n : ℕ) {φ : ℝ → ℝ} (hs : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) :
    ContDiff ℝ ∞ (truncated n φ) ∧ HasCompactSupport (truncated n φ) ∧
    tsupport (truncated n φ) ⊆ Ioi (0:ℝ) := by
  have ha : 0 < (n:ℝ)+1 := by positivity
  refine ⟨(sm.comp (contDiff_const.mul contDiff_id)).mul hs, hc.mul_left, ?_⟩
  apply subset_trans (closure_minimal (t:=Ici (((n:ℝ)+1)⁻¹)) ?_ isClosed_Ici)
    (fun x hx => (inv_pos.mpr ha).trans_le hx)
  intro r hr
  by_contra! h
  have h1 : ((n:ℝ)+1)*r ≤ 1 := by
    have hlt : r<1/((n:ℝ)+1) := by simpa [one_div] using (show r<((n:ℝ)+1)⁻¹ from lt_of_not_ge h)
    linarith [(lt_div_iff₀ ha).mp hlt]
  exact hr (by simp [truncated,tiny h1])

theorem eventually_agrees {r : ℝ} (hr : 0<r) (φ : ℝ → ℝ) :
    ∀ᶠ n : ℕ in atTop, truncated n φ =ᶠ[𝓝 r] φ := by
  have ht : Tendsto (fun n : ℕ => (n:ℝ)+1) atTop atTop := tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  filter_upwards [ht.eventually_gt_atTop (2/r)] with n hn
  have h : 2<((n:ℝ)+1)*r := (div_lt_iff₀ hr).mp hn
  filter_upwards [((continuous_const.mul continuous_id).continuousAt.eventually_const_lt h)] with x hx
  change 2<((n:ℝ)+1)*x at hx
  simp [truncated,flat hx.le]

private theorem step_bounds : ∃ C : ℝ, 0≤C ∧ ∀ x≥0,
    |x*deriv step x| ≤ C ∧ |x^2*deriv (deriv step) x| ≤ C := by
  have d := (contDiff_infty_iff_deriv.mp sm).2
  obtain ⟨a,ha⟩ := isCompact_Icc (α:=ℝ) (a:=0) (b:=2) |>.exists_bound_of_continuousOn
    (continuous_id.mul d.continuous).continuousOn
  obtain ⟨b,hb⟩ := isCompact_Icc (α:=ℝ) (a:=0) (b:=2) |>.exists_bound_of_continuousOn
    ((continuous_id.pow 2).mul (d.continuous_deriv (by simp))).continuousOn
  refine ⟨|a|+|b|,by positivity,?_⟩
  intro x hx
  by_cases hy : x ≤ 2
  · exact ⟨(ha _ ⟨hx,hy⟩).trans (by linarith [le_abs_self a,abs_nonneg b]),
      (hb _ ⟨hx,hy⟩).trans (by linarith [le_abs_self b,abs_nonneg a])⟩
  · have he : step =ᶠ[𝓝 x] fun _ => 1 := by
      filter_upwards [Ioi_mem_nhds (lt_of_not_ge hy)] with y h using flat h.le
    simp [he.deriv_eq,he.deriv.deriv_eq,add_nonneg (abs_nonneg a) (abs_nonneg b)]

private theorem second (n : ℕ) {φ : ℝ → ℝ} (h : ContDiff ℝ ∞ φ) (r : ℝ) :
    let a : ℝ := (n:ℝ)+1
    deriv (deriv (truncated n φ)) r =
      a^2*deriv (deriv step) (a*r)*φ r + 2*a*deriv step (a*r)*deriv φ r + step (a*r)*deriv (deriv φ) r := by
  let a : ℝ := (n:ℝ)+1
  let k := fun x : ℝ => step (a*x)
  let dk := fun x : ℝ => deriv step (a*x)*a
  have j (x : ℝ) : HasDerivAt (fun y => a*y) a x := by simpa using (hasDerivAt_id x).const_mul a
  have j₀ (x : ℝ) : HasDerivAt k (dk x) x :=
    ((sm.differentiable (by simp) _).hasDerivAt.comp x (j x))
  have j₁ := ((((contDiff_infty_iff_deriv.mp sm).2.differentiable (by simp) _).hasDerivAt.comp r (j r))).mul_const a
  change HasDerivAt dk (deriv (deriv step) (a*r)*a*a) r at j₁
  have f₀ (x : ℝ) := (h.differentiable (by simp) x).hasDerivAt
  have f₁ := ((contDiff_infty_iff_deriv.mp h).2.differentiable (by simp) r).hasDerivAt
  have first : deriv (truncated n φ) = fun x => dk x*φ x+k x*deriv φ x := by
    funext x; exact ((j₀ x).mul (f₀ x)).deriv
  rw [first]
  change deriv (dk*φ+k*deriv φ) r = _
  rw [((j₁.mul (f₀ r)).add ((j₀ r).mul f₁)).deriv]
  dsimp [dk,k,a]
  ring

/-- A single constant controls the singular radial majorant for every cutoff. -/
theorem jet_bound {φ : ℝ → ℝ} (h : ContDiff ℝ ∞ φ) (h0 : φ 0=0) {R : ℝ} (hR : 0≤R) :
    ∃ B : ℝ, 0≤B ∧ ∀ n : ℕ, ∀ r ∈ Ioc 0 R,
      |truncated n φ r| ≤ B*r ∧ |r*deriv (deriv (truncated n φ)) r| ≤ B := by
  obtain ⟨C,hC,hb⟩ := step_bounds
  have d := (contDiff_infty_iff_deriv.mp h).2
  obtain ⟨A,h₁⟩ := (isCompact_Icc (a:=(0:ℝ)) (b:=R)).exists_bound_of_continuousOn d.continuous.continuousOn
  obtain ⟨D,h₂⟩ := (isCompact_Icc (a:=(0:ℝ)) (b:=R)).exists_bound_of_continuousOn (d.continuous_deriv (by simp)).continuousOn
  let B := |A|+3*C*|A|+R*|D|
  have hB : 0≤B := by dsimp [B]; positivity
  refine ⟨B,hB,?_⟩
  intro n r hr
  have hx : r ∈ Icc (0:ℝ) R := ⟨hr.1.le,hr.2⟩
  have hφ : |φ r| ≤ |A| *r := by
    have v := (convex_Icc (0:ℝ) R).norm_image_sub_le_of_norm_deriv_le
      (fun x _ => h.differentiable (by simp) x) h₁ (left_mem_Icc.mpr hR) hx
    simp only [h0,sub_zero,Real.norm_eq_abs, abs_of_pos hr.1] at v
    exact v.trans (mul_le_mul_of_nonneg_right (le_abs_self _) hr.1.le)
  let a : ℝ := (n:ℝ)+1
  have ht := hb (a*r) (by exact mul_nonneg (by dsimp [a]; positivity) hr.1.le)
  have d1 : |deriv φ r| ≤ |A| := (h₁ _ hx).trans (le_abs_self _)
  have d2 : |deriv (deriv φ) r| ≤ |D| := (h₂ _ hx).trans (le_abs_self _)
  constructor
  · rw [truncated,abs_mul]
    have hv := mul_le_mul (ampl (a*r)) hφ (abs_nonneg _) zero_le_one
    have hh : |A| ≤ B := by dsimp [B]; linarith [mul_nonneg (mul_nonneg (by norm_num : (0:ℝ)≤3) hC) (abs_nonneg A),mul_nonneg hR (abs_nonneg D)]
    rw [one_mul] at hv
    exact hv.trans (mul_le_mul_of_nonneg_right hh hr.1.le)
  · rw [second n h]
    have rnn := hr.1.le
    have A₁ : |r*(a^2*deriv (deriv step) (a*r)*φ r)| ≤ C*|A| := by
      rw [abs_mul,abs_of_pos hr.1,abs_mul]
      calc
        _ ≤ r*(|a^2*deriv (deriv step) (a*r)| *(|A| *r)) := by gcongr
        _ = |(a*r)^2*deriv (deriv step) (a*r)| *|A| := by simp only [abs_mul,abs_pow,abs_of_pos hr.1]; ring
        _ ≤ C*|A| := by gcongr; exact ht.2
    have A₂ : |r*(2*a*deriv step (a*r)*deriv φ r)| ≤ 2*(C*|A|) := by
      rw [show r*(2*a*deriv step (a*r)*deriv φ r) = 2*((a*r*deriv step (a*r))*deriv φ r) by ring,
        abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2),abs_mul]
      gcongr
      exact ht.1
    have A₃ : |r*(step (a*r)*deriv (deriv φ) r)| ≤ R*|D| := by
      rw [abs_mul,abs_of_pos hr.1,abs_mul]
      simpa only [one_mul] using mul_le_mul hr.2 (mul_le_mul (ampl _) d2 (abs_nonneg _) zero_le_one)
        (mul_nonneg (abs_nonneg _) (abs_nonneg _)) hR
    change |r*(a^2*_ *_ + 2*a*_ *_ + step (a*r)*_)| ≤ B
    rw [mul_add,mul_add]
    apply (abs_add_le _ _).trans
    apply (add_le_add (abs_add_le _ _) le_rfl).trans
    apply (add_le_add (add_le_add A₁ A₂) A₃).trans
    dsimp [B]; linarith [abs_nonneg A]

#print axioms admissible
#print axioms jet_bound
end HBL.TypeIIDynamicSelection.QuadraticOriginCutoff
