import HBL.V7.Original34TerminalCutoff
import Mathlib.Analysis.SpecificLimits.Normed

noncomputable section
open Set Filter Metric
open scoped Topology ContDiff
namespace HBL.V7.Item37
open Original34TerminalCutoff

def shape (Θ : X → ℂ) (z : ℂ) (k : ℕ) : X → ℂ :=
  atom (fun x => Θ x - Θ ((2 : ℝ) • x)) z k 1

def unitCoef (z : ℂ) (l k : ℕ) (a : ℝ) : ℂ :=
  (a : ℂ) ^ z * (Real.log a : ℂ) ^ (l-k) * (l.choose k : ℂ)

def scale (δ : ℝ) (n : ℕ) : ℝ := δ * (1/2:ℝ)^n

theorem shape_annulus {Θ : X → ℂ} (ht : Cutoff Θ) (z : ℂ) (k : ℕ)
    {x : X} (hx : ‖x‖ ≤ 1/2 ∨ 2 ≤ ‖x‖) : shape Θ z k x = 0 := by
  simp only [shape,atom,inv_one,one_smul]
  have h2 : ‖(2:ℝ) • x‖ = 2 * ‖x‖ := by norm_num [norm_smul]
  rcases hx with hx|hx
  · rw [ht.inside x (by linarith),ht.inside _ (by linarith)]
    simp
  · rw [ht.outside x hx,ht.outside _ (by linarith)]
    simp

theorem shape_smooth {Θ : X → ℂ} (ht : Cutoff Θ) (z : ℂ) (k : ℕ) :
    ContDiff ℝ ∞ (shape Θ z k) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : x = 0
  · subst x
    apply (contDiffAt_const (c := (0:ℂ))).congr_of_eventuallyEq
    filter_upwards [Metric.ball_mem_nhds (0:X) (show (0:ℝ)<1/2 by norm_num)] with y hy
    exact shape_annulus ht z k (Or.inl (mem_ball_zero_iff.mp hy).le)
  have hl : ContDiffAt ℝ ∞ (fun y : X => (Real.log ‖y‖ : ℂ)) x :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp x
      ((contDiffAt_norm ℝ hx).log (norm_ne_zero_iff.mpr hx))
  have hp : ContDiffAt ℝ ∞ (fun y : X => (‖y‖ : ℂ) ^ z) x := by
    apply (hl.mul (contDiffAt_const (c := z))).cexp.congr_of_eventuallyEq
    filter_upwards [isOpen_ne.mem_nhds hx] with y hy
    rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hy)),
      Complex.ofReal_log (norm_nonneg y)]
  unfold shape atom
  simp only [inv_one,one_smul]
  exact ((ht.smooth.contDiffAt.sub (ht.smooth.contDiffAt.comp x
    (contDiffAt_id.const_smul (2:ℝ)))).mul hp).mul (hl.pow k)

theorem shell (Θ : X → ℂ) (z : ℂ) (l : ℕ) {a : ℝ} (ha : 0 < a)
    {x : X} (hx : x ≠ 0) :
    (∑ k ∈ Finset.range (l+1), unitCoef z l k a * shape Θ z k (a⁻¹ • x)) =
       atom Θ z l a x - atom Θ z l (a * (1/2)) x := by
  let y := a⁻¹ • x
  have hy : y ≠ 0 := smul_ne_zero (inv_ne_zero ha.ne') hx
  have hn : ‖x‖ = a * ‖y‖ := by
    conv_lhs => rw [← smul_inv_smul₀ ha.ne' x, norm_smul, Real.norm_eq_abs,abs_of_pos ha]
  have he : (a * (1/2))⁻¹ • x = (2:ℝ) • y := by
    unfold y
    rw [← mul_smul]
    norm_num [mul_inv_rev]
  simp only [unitCoef,shape,atom,inv_one,one_smul,he,hn, Complex.ofReal_mul,
    Complex.mul_cpow_ofReal_nonneg ha.le (norm_nonneg y),
    Real.log_mul ha.ne' (norm_ne_zero_iff.mpr hy), Complex.ofReal_add]
  rw [add_comm (Real.log a : ℂ),add_pow,Finset.mul_sum,Finset.mul_sum,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  unfold y
  ring

theorem expand (Θ : X → ℂ) (ht : Cutoff Θ) (z : ℂ) (l : ℕ) {δ : ℝ} (hd : 0 < δ)
    {x : X} (hx : x ≠ 0) :
    ∀ᶠ N : ℕ in atTop,
      (∑ n ∈ Finset.range N, ∑ k ∈ Finset.range (l+1),
        unitCoef z l k (scale δ n) * shape Θ z k ((scale δ n)⁻¹ • x)) = atom Θ z l δ x := by
  have h : Tendsto (scale δ) atTop (𝓝 0) := by
    unfold scale
    simpa only [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one
      (show (0:ℝ) ≤ 1/2 by norm_num) (by norm_num)).const_mul δ
  filter_upwards [h.eventually (gt_mem_nhds (show 0 < ‖x‖/2 by
    exact div_pos (norm_pos_iff.mpr hx) (by norm_num)))] with N hN
  have hp (n : ℕ) : 0 < scale δ n := by unfold scale; positivity
  have ht' : Θ ((scale δ N)⁻¹ • x) = 0 := by
    apply ht.outside
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr (hp N)),inv_mul_eq_div,
      le_div_iff₀ (hp N)]
    linarith
  have he (n : ℕ) : scale δ n * (1/2) = scale δ (n+1) := by
    simp [scale,pow_succ,mul_assoc]
  simp_rw [shell Θ z l (hp _) hx,he]
  rw [Finset.sum_range_sub' (fun n => atom Θ z l (scale δ n) x)]
  rw [show scale δ 0 = δ by simp [scale]]
  simp only [atom,ht',zero_mul,sub_zero]

#print axioms shape_annulus
#print axioms shape_smooth
#print axioms shell
#print axioms expand
end HBL.V7.Item37
