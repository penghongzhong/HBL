import Mathlib.Analysis.Convolution
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Tactic

/-! Near-diagonal integrability of the actual seven-factor Hartree interaction. -/
noncomputable section
open Filter MeasureTheory Set Metric
namespace HBL.TypeIIDynamicSelection.HartreeDiagonal
abbrev Space := EuclideanSpace ℝ (Fin 3)

def nearKernel (δ : ℝ) (z : Space) : ℝ :=
  if ‖z‖ < δ then (3 / Real.pi ^ 2) / ‖z‖ ^ 2 else 0

private theorem kernelPositive (δ : ℝ) (z : Space) : 0 ≤ nearKernel δ z := by
  unfold nearKernel; split <;> positivity

private theorem kernelEven (δ : ℝ) (x y : Space) : nearKernel δ (x-y) = nearKernel δ (y-x) := by
  simp only [nearKernel, norm_sub_rev x y]

theorem nearKernel_integrable (δ : ℝ) : Integrable (nearKernel δ) := by
  let f := fun z : Space => (3 / Real.pi ^ 2) / ‖z‖ ^ 2
  have hi : IntegrableOn f (ball 0 δ) := by
    apply integrableOn_ball_of_norm_le_rpow (C := 3 / Real.pi ^ 2) (α := 2) (by simp) (by norm_num)
    · filter_upwards with z
      dsimp [f]
      rw [Real.rpow_neg (by positivity), Real.rpow_two, abs_of_nonneg (show 0 ≤ 3 / Real.pi ^ 2 / ‖z‖ ^ 2 by positivity)]
      exact le_of_eq (div_eq_mul_inv _ _)
    · have hm : Measurable f := by unfold f; fun_prop
      exact hm.aestronglyMeasurable
  have heq : nearKernel δ = (ball 0 δ).indicator f := by
    ext z
    simp [nearKernel, Set.indicator, f]
  rw [heq]
  exact hi.integrable_indicator measurableSet_ball

/-- Exact integral of the normalized, truncated inverse-square potential. -/
theorem nearKernel_integral {δ : ℝ} (hδ : 0 < δ) :
    (∫ z, nearKernel δ z) = 12 / Real.pi * δ := by
  let f := fun r : ℝ => if r < δ then (3 / Real.pi ^ 2) / r ^ 2 else 0
  change (∫ z : Space, f ‖z‖) = _
  rw [integral_fun_norm_addHaar volume f]
  have hv : (volume : Measure Space).real (ball 0 1) = Real.pi * 4 / 3 := by
    simp [Measure.real, ENNReal.toReal_ofReal (show 0 ≤ Real.pi * 4 / 3 by positivity)]
  simp only [finrank_euclideanSpace_fin, hv, nsmul_eq_mul, smul_eq_mul, Nat.reduceSub]
  have he : (∫ r in Ioi (0:ℝ), r ^ 2 * f r) = ∫ _r in Ioo (0:ℝ) δ, 3 / Real.pi ^ 2 := by
    change _ = ∫ _r in Ioi 0 ∩ Iio δ, (3 / Real.pi ^ 2 : ℝ)
    rw [← setIntegral_indicator measurableSet_Iio]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro x hx
    dsimp [f]
    by_cases hlt : x < δ
    · simp [hlt, Set.indicator]
      field_simp [ne_of_gt (show 0 < x from hx)]
    · simp [hlt]
  rw [he]
  simp [Real.volume_real_Ioo_of_le hδ.le]
  field_simp [Real.pi_ne_zero]
  ring

private theorem translated_product (k a : Space → ℝ) (hk : Integrable k) (ha : Integrable a) :
    Integrable (fun p : Space × Space => k (p.1-p.2) * a p.2) (volume.prod volume) ∧
    (∫ p : Space × Space, k (p.1-p.2) * a p.2 ∂volume.prod volume) =
      (∫ z, k z) * ∫ y, a y := by
  have hi : Integrable (fun p : Space × Space => k (p.1-p.2) * a p.2) (volume.prod volume) := by
    simpa [mul_comm] using ha.convolution_integrand (ContinuousLinearMap.mul ℝ ℝ) hk
  refine ⟨hi, ?_⟩
  rw [integral_prod_symm _ hi]
  simp only [integral_mul_const, integral_sub_right_eq_self]
  exact integral_const_mul _ _

private theorem amplitude_bound (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    a^4 * b^3 ≤ a^7 + b^7 := by
  rcases le_total a b with h|h
  · calc
      a^4 * b^3 ≤ b^4 * b^3 := by gcongr
      _ ≤ a^7 + b^7 := by nlinarith [pow_nonneg ha 7, pow_add b 4 3]
  · calc
      a^4 * b^3 ≤ a^4 * a^3 := by gcongr
      _ ≤ a^7 + b^7 := by nlinarith [pow_nonneg hb 7, pow_add a 4 3]

/-- This bounds the absolute value density of the near-diagonal term in the weak
equation. Multiplication by a bounded spacetime test costs its supremum norm. -/
theorem nearInteraction_bound (u : Space → ℂ) (hu : Measurable u)
    (h₇ : Integrable (fun x => ‖u x‖ ^ 7)) {δ : ℝ} (hδ : 0 < δ) :
    let D := fun p : Space × Space => nearKernel δ (p.1-p.2) * (‖u p.2‖^4 * ‖u p.1‖^3)
    Integrable D (volume.prod volume) ∧
    (∫ p, D p ∂volume.prod volume) ≤ (24 / Real.pi * δ) * ∫ x, ‖u x‖^7 := by
  let a := fun y => ‖u y‖ ^ 7
  let m : Measure (Space × Space) := volume.prod volume
  let B := fun p : Space × Space => nearKernel δ (p.1-p.2) * a p.2
  let D := fun p : Space × Space => nearKernel δ (p.1-p.2) * (‖u p.2‖^4 * ‖u p.1‖^3)
  have ⟨hB, hI⟩ := translated_product (nearKernel δ) a (nearKernel_integrable δ) h₇
  have hB' : Integrable (fun p => B p.swap) m := hB.swap
  have hI' : (∫ p, B p.swap ∂m) = ∫ p, B p ∂m := by
    exact integral_prod_swap B
  have hdom : ∀ p : Space × Space, D p ≤ B p + B p.swap := by
    intro ⟨x,y⟩
    change _ ≤ nearKernel δ (x-y) * _ + nearKernel δ (y-x) * _
    rw [← kernelEven δ x y, ← mul_add]
    exact mul_le_mul_of_nonneg_left (amplitude_bound _ _ (norm_nonneg _) (norm_nonneg _)) (kernelPositive _ _)
  have hpos : ∀ p, 0 ≤ D p := fun p => mul_nonneg (kernelPositive _ _) (by positivity)
  have hkmeas : Measurable (nearKernel δ) := by
    unfold nearKernel
    exact Measurable.ite (measurableSet_lt continuous_norm.measurable measurable_const) (by fun_prop) measurable_const
  have hdmeas : Measurable D := by unfold D; fun_prop
  have hh : Integrable D m := by
    apply (hB.add hB').mono' hdmeas.aestronglyMeasurable
    filter_upwards with p
    change ‖D p‖ ≤ B p + B p.swap
    rw [Real.norm_of_nonneg (hpos p)]
    exact hdom p
  refine ⟨hh, ?_⟩
  calc
    (∫ p, D p ∂m) ≤ ∫ p, B p + B p.swap ∂m := integral_mono hh (hB.add hB') hdom
    _ = _ := by
      rw [integral_add hB hB', hI']
      change (∫ p, nearKernel δ (p.1-p.2) * a p.2 ∂volume.prod volume) +
        (∫ p, nearKernel δ (p.1-p.2) * a p.2 ∂volume.prod volume) = _
      rw [hI, nearKernel_integral hδ]
      dsimp [a]
      ring

/-- A single finite time window is represented by its restricted time measure.
Only the mass spacetime integral and the critical L¹⁰ spacetime integral enter. -/
theorem spacetime_nearInteraction_bound {μ : Measure ℝ} [SFinite μ]
    (u : ℝ × Space → ℂ) (hu : Measurable u)
    (h₂ : Integrable (fun p => ‖u p‖ ^ 2) (μ.prod volume))
    (h₁₀ : Integrable (fun p => ‖u p‖ ^ 10) (μ.prod volume))
    {δ : ℝ} (hδ : 0 < δ) :
    let m : Measure (Space × Space) := volume.prod volume
    let D := fun p : ℝ × (Space × Space) => nearKernel δ (p.2.1-p.2.2) *
      (‖u (p.1,p.2.2)‖ ^ 4 * ‖u (p.1,p.2.1)‖ ^ 3)
    Integrable D (μ.prod m) ∧
    (∫ p, D p ∂μ.prod m) ≤ (24 / Real.pi * δ) *
      ((∫ p, ‖u p‖^2 ∂μ.prod volume) + ∫ p, ‖u p‖^10 ∂μ.prod volume) := by
  let m : Measure (Space × Space) := volume.prod volume
  let D := fun p : ℝ × (Space × Space) => nearKernel δ (p.2.1-p.2.2) *
    (‖u (p.1,p.2.2)‖ ^ 4 * ‖u (p.1,p.2.1)‖ ^ 3)
  let A := fun p : ℝ × Space => ‖u p‖ ^ 7
  have hpow (x : ℝ) (hx : 0 ≤ x) : x ^ 7 ≤ x ^ 2 + x ^ 10 := by
    rcases le_total x 1 with h|h
    · exact (pow_le_pow_of_le_one hx h (by norm_num : 2 ≤ 7)).trans
        (le_add_of_nonneg_right (by positivity))
    · exact (pow_le_pow_right₀ h (by norm_num : 7 ≤ 10)).trans
        (le_add_of_nonneg_left (by positivity))
  have hAm : Measurable A := hu.norm.pow_const 7
  have hA : Integrable A (μ.prod volume) := by
    apply (h₂.add h₁₀).mono' hAm.aestronglyMeasurable
    filter_upwards with p
    change ‖‖u p‖ ^ 7‖ ≤ ‖u p‖ ^ 2 + ‖u p‖ ^ 10
    rw [Real.norm_of_nonneg (by positivity)]
    exact hpow _ (norm_nonneg _)
  have hf (p : ℝ × (Space × Space)) : 0 ≤ D p :=
    mul_nonneg (kernelPositive _ _) (by positivity)
  have hk : Measurable (nearKernel δ) := by
    unfold nearKernel
    exact Measurable.ite (measurableSet_lt continuous_norm.measurable measurable_const) (by fun_prop) measurable_const
  have hDm : Measurable D := by unfold D; fun_prop
  have hC : 0 ≤ 24 / Real.pi * δ := by positivity
  have hsections : ∀ᵐ t ∂μ, Integrable (fun p => D (t,p)) m ∧
      (∫ p, D (t,p) ∂m) ≤ (24 / Real.pi * δ) * ∫ y, A (t,y) := by
    filter_upwards [hA.prod_right_ae] with t ht
    exact nearInteraction_bound (fun x => u (t,x)) (hu.comp measurable_prodMk_left) ht hδ
  have hJ := (hA.integral_prod_left).const_mul (24 / Real.pi * δ)
  have houter : Integrable (fun t => ∫ p, D (t,p) ∂m) μ := by
    apply hJ.mono' (hDm.aestronglyMeasurable.integral_prod_right')
    filter_upwards [hsections] with t ht
    rw [Real.norm_of_nonneg (integral_nonneg (fun p => hf (t,p)))]
    exact ht.2
  have hi : Integrable D (μ.prod m) := by
    apply (integrable_prod_iff hDm.aestronglyMeasurable).2
    refine ⟨hsections.mono fun _ h => h.1, ?_⟩
    simpa only [Real.norm_of_nonneg (hf _)] using houter
  refine ⟨hi, ?_⟩
  calc
    (∫ p, D p ∂μ.prod m) = ∫ t, ∫ p, D (t,p) ∂m ∂μ := integral_prod _ hi
    _ ≤ ∫ t, (24 / Real.pi * δ) * (∫ y, A (t,y)) ∂μ :=
      integral_mono_ae houter hJ (hsections.mono fun _ h => h.2)
    _ = (24 / Real.pi * δ) * ∫ p, A p ∂μ.prod volume := by
      rw [integral_const_mul, integral_prod _ hA]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ hC
      rw [← integral_add h₂ h₁₀]
      exact integral_mono hA (h₂.add h₁₀) (fun p => hpow _ (norm_nonneg _))

end HBL.TypeIIDynamicSelection.HartreeDiagonal

#print axioms HBL.TypeIIDynamicSelection.HartreeDiagonal.nearKernel_integrable
#print axioms HBL.TypeIIDynamicSelection.HartreeDiagonal.nearKernel_integral
#print axioms HBL.TypeIIDynamicSelection.HartreeDiagonal.nearInteraction_bound

#print axioms HBL.TypeIIDynamicSelection.HartreeDiagonal.spacetime_nearInteraction_bound
