import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Choose
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
Three-dimensional terminal cutoff estimates for prescribed-rate v7, item 34.
All Cartesian partials are computed from the actual complex-valued field.
The tensor norm sums the real L² norms of all ordered Cartesian components.
No uniform estimates, integrability or convergence hypotheses on the symbol
or on its derivatives are assumed.
-/

noncomputable section
open MeasureTheory Set Filter Metric
open scoped Topology ContDiff
namespace HBL.V7.Original34TerminalCutoff
abbrev X := EuclideanSpace ℝ (Fin 3)
abbrev Coord (m : ℕ) := Fin m → Fin 3
def coord (m : ℕ) (i : Coord m) (f : X → ℂ) (x : X) :=
  iteratedFDeriv ℝ m f x (fun j => EuclideanSpace.basisFun (Fin 3) ℝ (i j))

/-- The actual three-dimensional power-log atom; a positive dilation
is applied to the cutoff, not to the terminal symbol. -/
def atom (Θ : X → ℂ) (z : ℂ) (l : ℕ) (a : ℝ) (x : X) : ℂ :=
  Θ (a⁻¹ • x) * (‖x‖ : ℂ) ^ z * (Real.log ‖x‖ : ℂ) ^ l

def coefficient (z : ℂ) (l k m : ℕ) (a : ℝ) : ℂ :=
  ((a : ℂ) ^ m)⁻¹ * (a : ℂ) ^ z * (Real.log a : ℂ) ^ (l-k) * (l.choose k : ℂ)

private theorem smooth {Θ : X → ℂ} (hΘ : ContDiff ℝ ∞ Θ)
    (z : ℂ) (l : ℕ) (a : ℝ) {x : X} (hx : x ≠ 0) :
    ContDiffAt ℝ ∞ (atom Θ z l a) x := by
  have hlog : ContDiffAt ℝ ∞ (fun y : X => (Real.log ‖y‖ : ℂ)) x :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp x
      ((contDiffAt_norm ℝ hx).log (norm_ne_zero_iff.mpr hx))
  have hpow : ContDiffAt ℝ ∞ (fun y : X => (‖y‖ : ℂ) ^ z) x := by
    apply (hlog.mul (contDiffAt_const (c := z))).cexp.congr_of_eventuallyEq
    filter_upwards [isOpen_ne.mem_nhds hx] with y hy
    rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hy)),
      Complex.ofReal_log (norm_nonneg y)]
  exact ((hΘ.contDiffAt.comp x (contDiffAt_id.const_smul a⁻¹)).mul hpow).mul (hlog.pow l)

private theorem coord_cont {f : X → ℂ} {x : X} (hf : ContDiffAt ℝ ∞ f x)
    (m : ℕ) (i : Coord m) : ContinuousAt (coord m i f) x :=
  (ContinuousMultilinearMap.apply ℝ (fun _ : Fin m => X) ℂ
    (fun j => EuclideanSpace.basisFun (Fin 3) ℝ (i j))).continuous.continuousAt.comp
    (hf.continuousAt_iteratedFDeriv (k := m) (by simp))

private theorem coord_congr {f g : X → ℂ} {x : X} (he : f =ᶠ[𝓝 x] g)
    (m : ℕ) (i : Coord m) : coord m i f x = coord m i g x := by
  unfold coord
  rw [(he.iteratedFDeriv ℝ m).eq_of_nhds]

private theorem coord_sum {ι : Type*} (s : Finset ι) (f : ι → X → ℂ)
    (c : ι → ℂ) (m : ℕ) (i : Coord m) {x : X}
    (hf : ∀ j ∈ s, ContDiffAt ℝ ∞ (f j) x) :
    coord m i (fun y => ∑ j ∈ s, c j * f j y) x =
      ∑ j ∈ s, c j * coord m i (f j) x := by
  have h (j) (hj : j ∈ s) : ContDiffAt ℝ m (f j) x :=
    (hf j hj).of_le (by simp)
  unfold coord
  change iteratedFDeriv ℝ m (fun y => ∑ j ∈ s, c j • f j y) x _ = _
  rw [iteratedFDeriv_fun_sum_apply (f := fun j y => c j • f j y)
      (fun j hj => (h j hj).const_smul (c j)), sum_apply]
  apply Finset.sum_congr rfl
  intro j hj
  rw [iteratedFDeriv_const_smul_apply' (h j hj)]
  rfl

private theorem coord_scale (m : ℕ) (i : Coord m) (f : X → ℂ) {a : ℝ} (ha : 0 < a)
    (x : X) :
    coord m i (fun y => f (a • y)) x = (a : ℂ) ^ m * coord m i f (a • x) := by
  let e : X ≃L[ℝ] X := {
    toFun := fun x => a • x
    invFun := fun x => a⁻¹ • x
    left_inv := inv_smul_smul₀ ha.ne'
    right_inv := smul_inv_smul₀ ha.ne'
    map_add' := smul_add a
    map_smul' := fun c x => smul_comm a c x
    continuous_toFun := by fun_prop
    continuous_invFun := by fun_prop }
  have hh := e.iteratedFDerivWithin_comp_right f uniqueDiffOn_univ
    (Set.mem_univ (e x)) m
  simp only [preimage_univ, iteratedFDerivWithin_univ] at hh
  change coord m i (f ∘ e) x = _
  unfold coord
  rw [hh, ContinuousMultilinearMap.compContinuousLinearMap_apply]
  let w := fun j => EuclideanSpace.basisFun (Fin 3) ℝ (i j)
  change iteratedFDeriv ℝ m f (a • x) (fun j => a • w j) = _
  rw [ContinuousMultilinearMap.map_smul_univ _ (fun _ => a) w]
  simp [w, Complex.real_smul]

/-- Exact triangular scaling law of the full Cartesian derivative tensor. -/
theorem atom_scale {Θ : X → ℂ} (hΘ : ContDiff ℝ ∞ Θ)
    (z : ℂ) (l m : ℕ) (i : Coord m) {a : ℝ} (ha : 0 < a) {x : X} (hx : x ≠ 0) :
    coord m i (atom Θ z l a) (a • x) =
      ∑ k ∈ Finset.range (l+1), coefficient z l k m a * coord m i (atom Θ z k 1) x := by
  let c := fun k => (a : ℂ) ^ z * (Real.log a : ℂ) ^ (l-k) * (l.choose k : ℂ)
  have hsc : (fun y => atom Θ z l a (a • y)) =ᶠ[𝓝 x]
      (fun y => ∑ k ∈ Finset.range (l+1), c k * atom Θ z k 1 y) := by
    filter_upwards [isOpen_ne.mem_nhds hx] with y hy
    simp only [atom, inv_smul_smul₀ ha.ne', norm_smul, Real.norm_eq_abs, abs_of_pos ha,
      Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg ha.le (norm_nonneg y),
      Real.log_mul ha.ne' (norm_ne_zero_iff.mpr hy), Complex.ofReal_add, inv_one, one_smul]
    rw [add_comm (Real.log a : ℂ), add_pow, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    dsimp [c]
    ring
  have h := coord_congr hsc m i
  rw [coord_scale m i _ ha, coord_sum _ (fun k => atom Θ z k 1) c m i
    (fun k _ => smooth hΘ z k 1 hx)] at h
  have hn : (a : ℂ) ^ m ≠ 0 := pow_ne_zero _ (Complex.ofReal_ne_zero.mpr ha.ne')
  rw [← inv_mul_cancel_left₀ hn (coord m i (atom Θ z l a) (a • x)), h, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  unfold coefficient c
  ring

private theorem coef_norm (z : ℂ) (l k m : ℕ) {a : ℝ} (ha : 0 < a) :
    ‖coefficient z l k m a‖ =
      (l.choose k : ℝ) * a ^ (z.re - m) * |Real.log a| ^ (l-k) := by
  unfold coefficient
  simp only [norm_mul, norm_inv, norm_pow, Complex.norm_real,
    Complex.norm_cpow_eq_rpow_re_of_pos ha, Real.norm_eq_abs, abs_of_pos ha,
    Complex.norm_natCast, Real.rpow_sub ha, Real.rpow_natCast]
  ring

private theorem log_limit (l : ℕ) {p : ℝ} (hp : 0 < p) :
    Tendsto (fun a : ℝ => a ^ p * |Real.log a| ^ l) (𝓝[>] 0) (𝓝 0) := by
  apply (isLittleO_abs_log_rpow_rpow_nhdsGT_zero l (neg_lt_zero.mpr hp)).tendsto_div_nhds_zero.congr'
  filter_upwards [self_mem_nhdsWithin] with a ha
  rw [Real.rpow_natCast, Real.rpow_neg (show 0 ≤ a from le_of_lt ha), div_inv_eq_mul, mul_comm]

private theorem log_bounded (l : ℕ) {p : ℝ} (hp : 0 < p) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ a : ℝ, 0 < a → a ≤ 1 → a ^ p * |Real.log a| ^ l ≤ B := by
  have hc : ContinuousOn (fun a : ℝ => a ^ p * |Real.log a| ^ l) (Icc 0 1) := by
    intro a ha
    rcases ha.1.eq_or_lt with rfl | hp'
    · apply ContinuousWithinAt.mono _ (show Icc (0:ℝ) 1 ⊆ Ici 0 from fun _ h => h.1)
      rw [← continuousWithinAt_Ioi_iff_Ici]
      simpa [ContinuousWithinAt, Real.zero_rpow hp.ne'] using log_limit l hp
    exact (((continuousAt_id.rpow_const (Or.inl hp'.ne')).mul
      ((Real.continuousAt_log hp'.ne').abs.pow l))).continuousWithinAt
  obtain ⟨B,hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  exact ⟨|B|, abs_nonneg _, fun a ha ha' => (le_abs_self _).trans
    ((hB a ⟨ha.le,ha'⟩).trans (le_abs_self _))⟩


private theorem sphere_bound (z : ℂ) (l m : ℕ) (i : Coord m) {p : ℝ} (hp : 0 < p) :
    ∃ B : ℝ, ∀ x : X, x ≠ 0 → ‖x‖ < 1 →
      ‖coord m i (atom (fun _ => 1) z l 1) x‖ ≤ B * ‖x‖ ^ (z.re - m - p) := by
  have hc (k : ℕ) : ContinuousOn (coord m i (atom (fun _ => 1) z k 1)) (sphere 0 1) := by
    intro y hy
    have hn : y ≠ 0 := norm_ne_zero_iff.mp (by rw [mem_sphere_zero_iff_norm.mp hy]; norm_num)
    exact (coord_cont (smooth contDiff_const z k 1 hn) m i).continuousWithinAt
  choose C hC using fun k => (isCompact_sphere (0:X) 1).exists_bound_of_continuousOn (hc k)
  choose D hD hD' using fun k => log_bounded (l-k) hp
  refine ⟨∑ k ∈ Finset.range (l+1), (l.choose k : ℝ) * D k * |C k|, ?_⟩
  intro x hx hx1
  let r := ‖x‖
  have hr : 0 < r := norm_pos_iff.mpr hx
  let y := r⁻¹ • x
  have hy : ‖y‖ = 1 := by
    change ‖r⁻¹ • x‖ = 1
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr)]
    exact inv_mul_cancel₀ hr.ne'
  have hy0 : y ≠ 0 := norm_ne_zero_iff.mp (by rw [hy]; norm_num)
  have hsc := atom_scale (Θ := fun _ => 1) contDiff_const z l m i hr hy0
  have hxy : r • y = x := smul_inv_smul₀ hr.ne' _
  rw [hxy] at hsc
  have he : atom (fun _ => 1) z l r = atom (fun _ => 1) z l 1 := rfl
  rw [he] at hsc
  rw [hsc, Finset.sum_mul]
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro k _
  rw [norm_mul, coef_norm _ _ _ _ hr]
  have hc' := (hC k y (mem_sphere_zero_iff_norm.mpr hy)).trans (le_abs_self _)
  calc
    _ = (l.choose k : ℝ) * (r ^ p * |Real.log r| ^ (l-k)) *
        ‖coord m i (atom (fun _ => 1) z k 1) y‖ * r ^ (z.re - m - p) := by
      rw [Real.rpow_sub hr (z.re - m) p]
      field_simp [(Real.rpow_pos_of_pos hr p).ne']
    _ ≤ (l.choose k : ℝ) * D k * |C k| * r ^ (z.re - m - p) := by
      apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hr.le _)
      exact mul_le_mul (mul_le_mul_of_nonneg_left (hD' k r hr hx1.le) (Nat.cast_nonneg _))
        hc' (norm_nonneg _) (mul_nonneg (Nat.cast_nonneg _) (hD k))

private theorem ae_meas {g : X → ℂ} (hc : ∀ x, x ≠ 0 → ContinuousAt g x) :
    AEStronglyMeasurable g volume := by
  have h : ContinuousOn g ({0}ᶜ : Set X) :=
    fun x hx => (hc x hx).continuousWithinAt
  simpa only [restrict_compl_singleton] using
    h.aestronglyMeasurable (μ := volume) (measurableSet_singleton _).compl

private theorem base_mem {Θ : X → ℂ} (hΘ : ContDiff ℝ ∞ Θ)
    (h₁ : ∀ x : X, ‖x‖ ≤ 1 → Θ x = 1) (h₂ : ∀ x : X, 2 ≤ ‖x‖ → Θ x = 0)
    (z : ℂ) (hz : 1/2 < z.re) (l m : ℕ) (hm : m ≤ 2) (i : Coord m) :
    MemLp (coord m i (atom Θ z l 1)) 2 volume := by
  let F := coord m i (atom Θ z l 1)
  have hco : ∀ x : X, x ≠ 0 → ContinuousAt F x :=
    fun _ hx => coord_cont (smooth hΘ z l 1 hx) m i
  have hme := ae_meas hco
  apply (memLp_two_iff_integrable_sq_norm hme).2
  let G := fun x : X => ‖F x‖ ^ 2
  let p := (z.re - 1/2) / 2
  have hp : 0 < p := by unfold p; linarith
  let q := z.re - m - p
  obtain ⟨B,hB⟩ := sphere_bound z l m i hp
  have hdim : Module.finrank ℝ X = 3 := by simp [X]
  have hnear : IntegrableOn G (ball 0 1) := by
    refine integrableOn_ball_of_norm_le_rpow (C := B^2) (α := -(q*2))
      (by rw [hdim]; norm_num) ?_ ?_ (by
        unfold G
        simp only [pow_two]
        exact hme.norm.mul hme.norm)
    · rw [hdim]
      have hm' : (m:ℝ) ≤ 2 := by exact_mod_cast hm
      unfold q p
      push_cast
      linarith
    filter_upwards [ae_restrict_mem (μ := (volume : Measure X)) measurableSet_ball,
      ae_restrict_of_ae (show ∀ᵐ x : X, x ≠ 0 by simp [ae_iff])] with x hx hx0
    have hne : atom Θ z l 1 =ᶠ[𝓝 x] atom (fun _ => 1) z l 1 := by
      filter_upwards [isOpen_ball.mem_nhds hx] with y hy
      simp only [atom, inv_one, one_smul, h₁ y (mem_ball_zero_iff.mp hy).le]
    have he : F x = coord m i (atom (fun _ => 1) z l 1) x := coord_congr hne _ _
    have h := pow_le_pow_left₀ (norm_nonneg _) (hB x hx0 (mem_ball_zero_iff.mp hx)) 2
    rw [mul_pow] at h
    dsimp only [G]
    rw [Real.norm_of_nonneg (sq_nonneg _), he, neg_neg, Real.rpow_mul (norm_nonneg x),
      Real.rpow_two]
    exact h
  have hmid : IntegrableOn G (closedBall 0 2 \ ball 0 1) := by
    apply ContinuousOn.integrableOn_compact ((isCompact_closedBall _ _).diff isOpen_ball)
    intro x hx
    have hx0 : x ≠ 0 := by
      intro he
      apply hx.2
      simp [he]
    exact ((hco x hx0).norm.pow 2).continuousWithinAt
  have hfar : IntegrableOn G (closedBall 0 2)ᶜ := by
    apply (integrableOn_zero (ε' := ℝ)).congr_fun _ (measurableSet_closedBall.compl)
    intro x hx
    have he : atom Θ z l 1 =ᶠ[𝓝 x] (fun _ => 0) := by
      filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds hx] with y hy
      have hy' : 2 ≤ ‖y‖ := (not_le.mp (mt mem_closedBall_zero_iff.mpr hy)).le
      simp [atom,h₂ _ hy']
    have hf : F x = 0 := by
      rw [show F x = coord m i (fun _ => 0) x from coord_congr he _ _]
      simp [coord]
    simp [G, hf]
  apply integrableOn_univ.mp
  apply ((hnear.union hmid).union hfar).mono_set
  exact fun x _ => by by_cases h : x ∈ ball (0:X) 1 <;>
    by_cases k : x ∈ closedBall (0:X) 2 <;> simp [h,k]


private theorem norm_ae {f g : X → ℂ} (he : f =ᵐ[volume] g) :
    lpNorm f 2 volume = lpNorm g 2 volume := by
  unfold lpNorm
  rw [eLpNorm_congr_ae he]

private theorem dilation {F : X → ℂ} (hF : MemLp F 2 volume)
    (hc : ∀ x, x ≠ 0 → ContinuousAt F x) {a : ℝ} (ha : 0 < a) :
    MemLp (fun x : X => F (a⁻¹ • x)) 2 volume ∧
    lpNorm (fun x : X => F (a⁻¹ • x)) 2 volume = a ^ (3/2:ℝ) * lpNorm F 2 volume := by
  have hm : AEStronglyMeasurable (fun x : X => F (a⁻¹ • x)) volume := by
    refine ae_meas fun x hx => ?_
    exact (hc _ (smul_ne_zero (inv_ne_zero ha.ne') hx)).comp
      (show ContinuousAt (fun y : X => a⁻¹ • y) x by fun_prop)
  constructor
  · apply (memLp_two_iff_integrable_sq_norm hm).2
    exact (integrable_comp_smul_iff volume (fun x => ‖F x‖ ^ 2) (inv_ne_zero ha.ne')).2
      ((memLp_two_iff_integrable_sq_norm hF.aestronglyMeasurable).1 hF)
  rw [lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by norm_num) hm,
      lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by norm_num) hF.aestronglyMeasurable]
  norm_num
  rw [Measure.integral_comp_inv_smul volume (fun x => ‖F x‖ ^ 2) a]
  have hd : Module.finrank ℝ X = 3 := by simp [X]
  rw [hd, abs_of_pos (pow_pos ha _), smul_eq_mul, Real.mul_rpow (by positivity)
    (integral_nonneg fun _ => sq_nonneg _), ← Real.rpow_natCast a 3, ← Real.rpow_mul ha.le]
  norm_num [div_eq_mul_inv]

def logWeight (a : ℝ) := Real.sqrt (1 + (Real.log a)^2)

private theorem logWeight_one (a : ℝ) : 1 ≤ logWeight a := by
  unfold logWeight
  exact Real.one_le_sqrt.mpr (le_add_of_nonneg_right (sq_nonneg _))

private theorem logWeight_abs (a : ℝ) : |Real.log a| ≤ logWeight a := by
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (le_add_of_nonneg_left (by norm_num : (0:ℝ) ≤ 1))

private theorem weight_limit (l : ℕ) {p : ℝ} (hp : 0 < p) :
    Tendsto (fun a : ℝ => a ^ p * logWeight a ^ l) (𝓝[>] 0) (𝓝 0) := by
  have h := (log_limit l hp).const_mul (2^l)
  rw [mul_zero] at h
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
  · filter_upwards [self_mem_nhdsWithin] with a ha
    have hapos : 0 < a := ha
    have hpos := (logWeight_one a).trans' (show (0:ℝ) ≤ 1 by norm_num)
    positivity
  filter_upwards [self_mem_nhdsWithin, Real.tendsto_log_nhdsGT_zero.eventually
    (eventually_le_atBot (-1))] with a ha hlog
  have ha' : 0 < a := ha
  have h' : logWeight a ≤ 2 * |Real.log a| := by
    unfold logWeight
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity, ?_⟩
    rw [mul_pow, sq_abs]
    nlinarith
  rw [show 2^l * (a^p * |Real.log a|^l) = a^p * (2 * |Real.log a|)^l by rw [mul_pow]; ring]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀
    ((show (0:ℝ) ≤ 1 by norm_num).trans (logWeight_one a)) h' _) (Real.rpow_nonneg ha'.le _)


structure Cutoff (Θ : X → ℂ) : Prop where
  smooth : ContDiff ℝ ∞ Θ
  inside : ∀ x : X, ‖x‖ ≤ 1 → Θ x = 1
  outside : ∀ x : X, 2 ≤ ‖x‖ → Θ x = 0

private theorem monomial_bound {Θ : X → ℂ} (ht : Cutoff Θ)
    {ν : ℝ} (hν : 1 < ν) (z : ℂ) (hz : ν - 1/2 ≤ z.re)
    (l L : ℕ) (hl : l ≤ L) (m : ℕ) (hm : m ≤ 2) (i : Coord m) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ a : ℝ, 0 < a → a < 1 →
      MemLp (coord m i (atom Θ z l a)) 2 volume ∧
      lpNorm (coord m i (atom Θ z l a)) 2 volume ≤
        B * (a ^ (ν + 1 - m) * logWeight a ^ L) := by
  let F := fun k => coord m i (atom Θ z k 1)
  have hF (k) : MemLp (F k) 2 volume :=
    base_mem ht.smooth ht.inside ht.outside z (by linarith) k m hm i
  let B := fun k => (l.choose k : ℝ) * lpNorm (F k) 2 volume
  refine ⟨∑ k ∈ Finset.range (l+1), B k, Finset.sum_nonneg (fun k _ =>
    mul_nonneg (Nat.cast_nonneg _) lpNorm_nonneg), ?_⟩
  intro a ha ha'
  have hDil (k) := dilation (hF k)
    (fun x hx => coord_cont (smooth ht.smooth z k 1 hx) m i) ha
  let G := fun k => coefficient z l k m a • (fun x : X => F k (a⁻¹ • x))
  have hG (k) : MemLp (G k) 2 volume := (hDil k).1.const_smul _
  let s := Finset.range (l+1)
  have he : coord m i (atom Θ z l a) =ᵐ[volume] ∑ k ∈ s, G k := by
    filter_upwards [show ∀ᵐ x : X, x ≠ 0 by simp [ae_iff]] with x hx
    have hh := atom_scale ht.smooth z l m i ha (smul_ne_zero (inv_ne_zero ha.ne') hx)
    rw [smul_inv_smul₀ ha.ne'] at hh
    rw [Finset.sum_apply]
    exact hh
  constructor
  · have hs : MemLp (∑ k ∈ s, G k) 2 volume := by
      simpa only [← Finset.sum_apply] using memLp_finsetSum s (f := G) (fun k _ => hG k)
    exact hs.ae_eq he.symm
  rw [norm_ae he, Finset.sum_mul]
  apply (lpNorm_sum_le (s := s) (f := G) (fun k _ => hG k) (by norm_num)).trans
  apply Finset.sum_le_sum
  intro k _
  unfold G
  rw [lpNorm_const_smul, coe_nnnorm, coef_norm z l k m ha, (hDil k).2]
  calc
    _ = B k * (a ^ (z.re - m + 3/2) * |Real.log a| ^ (l-k)) := by
      rw [Real.rpow_add ha]
      unfold B
      ring
    _ ≤ B k * (a ^ (ν + 1 - m) * logWeight a ^ L) := by
      apply mul_le_mul_of_nonneg_left _ (mul_nonneg (Nat.cast_nonneg _) lpNorm_nonneg)
      exact mul_le_mul (Real.rpow_le_rpow_of_exponent_ge ha ha'.le (by linarith))
        ((pow_le_pow_left₀ (abs_nonneg _) (logWeight_abs a) (l-k)).trans
          (pow_le_pow_right₀ (logWeight_one a) ((Nat.sub_le _ _).trans hl)))
        (by positivity) (by positivity)

/-- Ordered Cartesian components of the full gradient or Hessian. -/
def homogeneousNorm (m : ℕ) (f : X → ℂ) : ℝ :=
  Real.sqrt (∑ i : Coord m, (lpNorm (coord m i f) 2 volume)^2)

/-- Finite lists of exponent/log-degree/coefficient triples implement all
finite symbols, allowing repeated exponents and zero coefficients. -/
def terminal {ι : Type*} (s : Finset ι) (Θ : X → ℂ) (z : ι → ℂ) (l : ι → ℕ)
    (c : ι → ℂ) (a : ℝ) (x : X) : ℂ :=
  ∑ j ∈ s, c j * atom Θ (z j) (l j) a x

theorem terminal_formula {ι : Type*} (s : Finset ι) (Θ : X → ℂ) (z : ι → ℂ) (l : ι → ℕ)
    (c : ι → ℂ) (a : ℝ) (x : X) :
    terminal s Θ z l c a x =
      Θ (a⁻¹ • x) * ∑ j ∈ s, c j * (‖x‖ : ℂ) ^ (z j) * (Real.log ‖x‖ : ℂ) ^ (l j) := by
  rw [terminal, Finset.mul_sum]
  exact Finset.sum_congr rfl (fun _ _ => by unfold atom; ring)

private theorem component_bound {ι : Type*} (s : Finset ι) {Θ : X → ℂ} (ht : Cutoff Θ)
    {ν : ℝ} (hν : 1 < ν) (z : ι → ℂ) (hz : ∀ j ∈ s, ν - 1/2 ≤ (z j).re)
    (l : ι → ℕ) (L : ℕ) (hl : ∀ j ∈ s, l j ≤ L) (c : ι → ℂ)
    (m : ℕ) (hm : m ≤ 2) (i : Coord m) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ a : ℝ, 0 < a → a < 1 →
      MemLp (coord m i (terminal s Θ z l c a)) 2 volume ∧
      lpNorm (coord m i (terminal s Θ z l c a)) 2 volume ≤
        B * (a ^ (ν + 1 - m) * logWeight a ^ L) := by
  classical
  choose! C hC hC' using fun j hj =>
    monomial_bound ht hν (z j) (hz j hj) (l j) L (hl j hj) m hm i
  refine ⟨∑ j ∈ s, ‖c j‖ * C j, Finset.sum_nonneg fun j hj =>
    mul_nonneg (norm_nonneg _) (hC j hj), ?_⟩
  intro a ha ha'
  let f := fun j => atom Θ (z j) (l j) a
  let G := fun j => c j • coord m i (f j)
  have hG (j) (hj : j ∈ s) : MemLp (G j) 2 volume :=
    (hC' j hj a ha ha').1.const_smul _
  have he : coord m i (terminal s Θ z l c a) =ᵐ[volume] ∑ j ∈ s, G j := by
    filter_upwards [show ∀ᵐ x : X, x ≠ 0 by simp [ae_iff]] with x hx
    rw [Finset.sum_apply]
    exact coord_sum s f c m i (fun j _ => smooth ht.smooth (z j) (l j) a hx)
  constructor
  · have hs : MemLp (∑ j ∈ s, G j) 2 volume := by
      simpa only [← Finset.sum_apply] using memLp_finsetSum s (f := G) hG
    exact hs.ae_eq he.symm
  rw [norm_ae he, Finset.sum_mul]
  apply (lpNorm_sum_le hG (by norm_num)).trans
  apply Finset.sum_le_sum
  intro j hj
  rw [show G j = c j • coord m i (f j) from rfl, lpNorm_const_smul, coe_nnnorm, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hC' j hj a ha ha').2 (norm_nonneg _)

/-- All distributional spatial derivatives up to order two, against
arbitrary compactly supported smooth complex tests on the whole space.
In degree zero the ordered tensor is the function itself. -/
def SobolevTwo (f : X → ℂ) : Prop :=
  (∀ m : ℕ, m ≤ 2 → ∀ i : Coord m, MemLp (coord m i f) 2 volume) ∧
  ∀ m : ℕ, m < 2 → ∀ i : Coord (m+1),
    ∀ φ : X → ℂ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      (∫ x : X, coord m (Fin.tail i) f x *
        fderiv ℝ φ x (EuclideanSpace.basisFun (Fin 3) ℝ (i 0))) =
          -(∫ x : X, coord (m+1) i f x * φ x)

/-- A single point is removable for these weak derivative identities.
For each direction, erase its exceptional line in the two representatives;
it has zero three-dimensional measure. On every parallel line the
modified representative then has an everywhere classical line derivative. -/
private theorem punctured_ibp (F G : X → ℂ) (v : X)
    (hF : MemLp F 2 volume) (hG : MemLp G 2 volume)
    (hd : ∀ x, x ≠ 0 → HasLineDerivAt ℝ F (G x) x v)
    (φ : X → ℂ) (hφ : ContDiff ℝ ∞ φ) (hs : HasCompactSupport φ) :
    (∫ x : X, F x * fderiv ℝ φ x v) = -(∫ x : X, G x * φ x) := by
  classical
  let S := Submodule.span ℝ ({v} : Set X)
  have hv : v ∈ S := Submodule.subset_span (Set.mem_singleton _)
  have hn : S ≠ ⊤ := by
    intro he
    have h : Module.finrank ℝ S ≤ 1 := by
      simpa only [Set.toFinset_singleton, Finset.card_singleton] using
        (finrank_span_le_card (R := ℝ) ({v} : Set X))
    rw [he] at h
    simp [X] at h
  have hnull : ∀ᵐ x : X, x ∉ S := by
    rw [ae_iff]
    simp only [not_not]
    exact Measure.addHaar_submodule (volume : Measure X) S hn
  let drop := fun (f : X → ℂ) (x : X) => if x ∈ S then (0:ℂ) else f x
  have he (f : X → ℂ) : f =ᵐ[volume] drop f := by
    filter_upwards [hnull] with x hx
    simp [drop,hx]
  have hline (x : X) : HasLineDerivAt ℝ (drop F) (drop G x) x v := by
    by_cases hx : x ∈ S
    · have hzero : (fun t : ℝ => drop F (x + t • v)) = fun _ => 0 := by
        funext t
        simp [drop, S.add_mem hx (S.smul_mem t hv)]
      unfold HasLineDerivAt
      rw [hzero, show drop G x = 0 by simp [drop,hx]]
      exact hasDerivAt_const _ _
    · rw [show drop G x = G x by simp [drop,hx]]
      have hx0 : x ≠ 0 := fun h => hx (h.symm ▸ S.zero_mem)
      apply (hd x hx0).congr_of_eventuallyEq
      filter_upwards [S.closed_of_finiteDimensional.isOpen_compl.mem_nhds hx] with y hy
      simp [drop, show y ∉ S from hy]
  have hF' : MemLp (drop F) 2 volume := hF.ae_eq (he F)
  have hG' : MemLp (drop G) 2 volume := hG.ae_eq (he G)
  have hm : MemLp φ 2 volume := hφ.continuous.memLp_of_hasCompactSupport hs
  have hdφ : MemLp (fun x => fderiv ℝ φ x v) 2 volume :=
    ((hφ.continuous_fderiv (by norm_num)).clm_apply continuous_const).memLp_of_hasCompactSupport
      (hs.fderiv_apply ℝ v)
  calc
    _ = ∫ x : X, drop F x * fderiv ℝ φ x v := by
      exact integral_congr_ae ((he F).mul Filter.EventuallyEq.rfl)
    _ = -(∫ x : X, drop G x * φ x) :=
      integral_bilinear_hasLineDerivAt_right_eq_neg_left_of_integrable
        (B := ContinuousLinearMap.mul ℝ ℂ) (f := drop F) (f' := drop G)
        (g := φ) (g' := fun x => fderiv ℝ φ x v) (v := v)
        (hG'.integrable_mul hm) (hF'.integrable_mul hdφ) (hF'.integrable_mul hm)
        (fun x _ => hline x) (fun x _ =>
          ((hφ.differentiable (by norm_num) x).hasFDerivAt.hasLineDerivAt v))
    _ = _ := congrArg Neg.neg (integral_congr_ae ((he G).symm.mul Filter.EventuallyEq.rfl))

private theorem weak_of_smooth_off_zero (f : X → ℂ)
    (hc : ∀ x, x ≠ 0 → ContDiffAt ℝ ∞ f x)
    (hm : ∀ m : ℕ, m ≤ 2 → ∀ i : Coord m, MemLp (coord m i f) 2 volume) :
    SobolevTwo f := by
  refine ⟨hm, ?_⟩
  intro m h i
  apply punctured_ibp _ _ _ (hm _ h.le _) (hm _ h _)
  intro x hx
  let b := EuclideanSpace.basisFun (Fin 3) ℝ
  let w := fun j => b (i j)
  have hc' : ContDiffAt ℝ (↑(m+1):ℕ∞ω) f x := (hc x hx).of_le (by simp)
  have hd := hc'.differentiableAt_iteratedFDeriv (m := m) (Nat.cast_lt.2 m.lt_succ_self)
  have hdc : DifferentiableAt ℝ (coord m (Fin.tail i) f) x :=
    (ContinuousMultilinearMap.apply ℝ (fun _ : Fin m => X) ℂ (Fin.tail w)).differentiableAt.comp x hd
  have hg : coord (m+1) i f x =
      fderiv ℝ (coord m (Fin.tail i) f) x (b (i 0)) :=
    hd.iteratedFDeriv_succ_apply_left' (m := w)
  rw [hg]
  exact hdc.hasFDerivAt.hasLineDerivAt _

private theorem tensor_bound {ι : Type*} (s : Finset ι) {Θ : X → ℂ} (ht : Cutoff Θ)
    {ν : ℝ} (hν : 1 < ν) (z : ι → ℂ) (hz : ∀ j ∈ s, ν - 1/2 ≤ (z j).re)
    (l : ι → ℕ) (L : ℕ) (hl : ∀ j ∈ s, l j ≤ L) (c : ι → ℂ)
    (m : ℕ) (hm : m ≤ 2) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ a : ℝ, 0 < a → a < 1 →
      homogeneousNorm m (terminal s Θ z l c a) ≤
        B * (a ^ (ν + 1 - m) * logWeight a ^ L) := by
  choose C _ hC using component_bound s ht hν z hz l L hl c m hm
  refine ⟨Real.sqrt (∑ i, C i ^ 2), Real.sqrt_nonneg _, ?_⟩
  intro a ha ha'
  let w := a ^ (ν + 1 - m) * logWeight a ^ L
  have hw : 0 ≤ w := mul_nonneg (Real.rpow_nonneg ha.le _)
    (pow_nonneg ((show (0:ℝ) ≤ 1 by norm_num).trans (logWeight_one a)) _)
  change Real.sqrt _ ≤ _ * w
  rw [← Real.sqrt_sq hw, ← Real.sqrt_mul (Finset.sum_nonneg (fun _ _ => sq_nonneg _)),
    Finset.sum_mul]
  apply Real.sqrt_le_sqrt
  apply Finset.sum_le_sum
  intro i _
  rw [← mul_pow]
  exact pow_le_pow_left₀ lpNorm_nonneg (hC i a ha ha').2 _

/-- The terminal symbol may be indexed by any finite set of triples
(exponent, logarithmic degree, complex coefficient). In manuscript
notation z j = ζ j - 1/2 + ξ j * I and L* = s.sup l. Neither radiality
of the fixed cutoff nor reality of its values is needed. -/
theorem original34_terminal_cutoff {ι : Type*} (s : Finset ι)
    (Θ : X → ℂ) (ht : Cutoff Θ) (ν : ℝ) (hν : 1 < ν)
    (z : ι → ℂ) (hz : ∀ j ∈ s, ν - 1/2 ≤ (z j).re)
    (l : ι → ℕ) (c : ι → ℂ) :
    let f := terminal s Θ z l c
    (∀ a : ℝ, 0 < a → a < 1 → SobolevTwo (f a)) ∧
    (∃ C : ℝ, 0 < C ∧ ∀ m : ℕ, (m = 1 ∨ m = 2) → ∀ a : ℝ, 0 < a → a < 1 →
      homogeneousNorm m (f a) ≤ C * a ^ (ν + 1 - m) * logWeight a ^ (s.sup l)) ∧
    Tendsto (fun a : ℝ => homogeneousNorm 1 (f a) + homogeneousNorm 2 (f a))
      (𝓝[>] 0) (𝓝 0) := by
  intro f
  have hl (j) (hj : j ∈ s) : l j ≤ s.sup l := Finset.le_sup hj
  constructor
  · intro a ha ha'
    apply weak_of_smooth_off_zero
    · intro x hx
      exact ContDiffAt.sum (f := fun j y => c j * atom Θ (z j) (l j) a y)
        (fun j _ => contDiffAt_const.mul (smooth ht.smooth (z j) (l j) a hx))
    intro m hm i
    exact ((component_bound s ht hν z hz l _ hl c m hm i).choose_spec.2 a ha ha').1
  obtain ⟨B,hB,h₁⟩ := tensor_bound s ht hν z hz l _ hl c 1 (by norm_num)
  obtain ⟨D,hD,h₂⟩ := tensor_bound s ht hν z hz l _ hl c 2 (by norm_num)
  constructor
  · refine ⟨B+D+1, by linarith, ?_⟩
    intro m hm a ha ha'
    have hp := (show (0:ℝ) ≤ 1 by norm_num).trans (logWeight_one a)
    rw [mul_assoc]
    rcases hm with rfl | rfl
    · exact (h₁ a ha ha').trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
    · exact (h₂ a ha ha').trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
  have hlim := ((weight_limit (s.sup l) (show 0 < ν + 1 - (↑(1:ℕ):ℝ) by
    push_cast; linarith)).const_mul B).add
      ((weight_limit (s.sup l) (show 0 < ν + 1 - (↑(2:ℕ):ℝ) by
        push_cast; linarith)).const_mul D)
  rw [mul_zero, mul_zero, add_zero] at hlim
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
  · exact Eventually.of_forall fun a =>
      add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ) < 1 by norm_num)] with a ha
  exact add_le_add (h₁ a ha.1 ha.2) (h₂ a ha.1 ha.2)

#print axioms atom_scale
#print axioms terminal_formula
#print axioms original34_terminal_cutoff
end HBL.V7.Original34TerminalCutoff

