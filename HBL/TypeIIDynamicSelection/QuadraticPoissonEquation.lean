import HBL.TypeIIDynamicSelection.QuadraticPoissonSeed

noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace HBL.TypeIIDynamicSelection.QuadraticPoissonEquation
open HBL.TypeIIDynamicSelection.QuadraticPoissonSeed

private def positivePart (F : ℝ → ℝ) := (Ioi (0:ℝ)).indicator F
private def d₁ (F : ℝ → ℝ) (y : ℝ) := y*positivePart F y
private def d₂ (F : ℝ → ℝ) (y : ℝ) := y^2*positivePart F y

private theorem rows {F : ℝ → ℝ} {C : ℝ} (hC : 0 ≤ C) (hf : Measurable F)
    (hb : ∀ y, 0 < y → |F y| ≤ C/(1+y^2)) :
    (∀ a b, IntervalIntegrable (d₁ F) volume a b) ∧
    (∀ a b, IntervalIntegrable (d₂ F) volume a b) := by
  have hm : Measurable (positivePart F) := hf.indicator measurableSet_Ioi
  have h (y : ℝ) : ‖d₁ F y‖ ≤ C ∧ ‖d₂ F y‖ ≤ C := by
    by_cases hy : 0 < y
    · have hp := (le_div_iff₀ (show 0 < 1+y^2 by positivity)).mp (hb y hy)
      simp only [d₁,d₂,positivePart,indicator_of_mem (show y ∈ Ioi (0:ℝ) from hy),
        Real.norm_eq_abs,abs_mul,abs_pow,abs_of_pos hy]
      have hy1 : y ≤ 1+y^2 := by nlinarith [sq_nonneg (y-1/2)]
      constructor <;> nlinarith only [hp,mul_le_mul_of_nonneg_right hy1 (abs_nonneg (F y)),abs_nonneg (F y)]
    · simp [d₁,d₂,positivePart,hy,hC]
  constructor <;> intro a b <;> apply intervalIntegrable_iff.mpr
  · exact (intervalIntegrable_iff.mp (show IntervalIntegrable (fun _ : ℝ => C) volume a b from intervalIntegrable_const)).mono'
      (measurable_id.mul hm).aestronglyMeasurable (.of_forall fun y => (h y).1)
  · exact (intervalIntegrable_iff.mp (show IntervalIntegrable (fun _ : ℝ => C) volume a b from intervalIntegrable_const)).mono'
      ((measurable_id.pow_const 2).mul hm).aestronglyMeasurable (.of_forall fun y => (h y).2)

private theorem representation {F : ℝ → ℝ} {C : ℝ} (hC : 0 ≤ C) (hf : Measurable F)
    (hb : ∀ y, 0 < y → |F y| ≤ C/(1+y^2)) (r : ℝ) :
    seed F r = (∫ y in (0:ℝ)..r, d₂ F y)-r*(∫ y in (0:ℝ)..r, d₁ F y) := by
  obtain ⟨h1,h2⟩ := rows hC hf hb
  rw [← intervalIntegral.integral_const_mul,← intervalIntegral.integral_sub (h2 0 r) ((h1 0 r).const_mul _)]
  by_cases hr : 0 ≤ r
  · rw [seed_interval F hr,← intervalIntegral.integral_neg]
    apply intervalIntegral.integral_congr
    intro y hy
    rw [uIcc_of_le hr] at hy
    by_cases h : 0 < y
    · simp only [d₁,d₂,positivePart,indicator_of_mem (show y ∈ Ioi (0:ℝ) from h)]
      ring
    · have hy0 : y=0 := le_antisymm (le_of_not_gt h) hy.1
      simp [hy0,d₁,d₂]
  · have e : seed F r = 0 := by
      unfold seed
      rw [integral_eq_zero_of_ae,neg_zero]
      filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (0:ℝ)))] with y hy
      have hh : r-y ≤ 0 := by change 0 < y at hy; linarith
      simp [max_eq_right hh]
    rw [e,intervalIntegral.integral_of_ge (le_of_not_ge hr)]
    symm
    rw [neg_eq_zero]
    apply integral_eq_zero_of_ae
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioc (a := r) (b := 0))] with y hy
    simp [d₁,d₂,positivePart,not_lt.mpr hy.2]

theorem seed_continuous {F : ℝ → ℝ} {C : ℝ} (hC : 0 ≤ C) (hf : Measurable F)
    (hb : ∀ y, 0 < y → |F y| ≤ C/(1+y^2)) : Continuous (seed F) := by
  obtain ⟨h1,h2⟩ := rows hC hf hb
  rw [funext (representation hC hf hb)]
  exact (intervalIntegral.continuous_primitive h2 0).sub
    (continuous_id.mul (intervalIntegral.continuous_primitive h1 0))

theorem seed_ode {F : ℝ → ℝ} {C : ℝ} (hC : 0 ≤ C) (hf : Measurable F)
    (hb : ∀ y, 0 < y → |F y| ≤ C/(1+y^2)) (hc : ∀ r, 0 < r → ContinuousAt F r)
    {r : ℝ} (hr : 0 < r) :
    DifferentiableAt ℝ (seed F) r ∧ HasDerivAt (deriv (seed F)) (-r*F r) r := by
  obtain ⟨h1,h2⟩ := rows hC hf hb
  have hm : Measurable (positivePart F) := hf.indicator measurableSet_Ioi
  have cp (t : ℝ) (ht : 0 < t) : ContinuousAt (positivePart F) t := by
    apply (hc t ht).congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds ht] with y hy
    simp [positivePart,hy]
  let s := fun t : ℝ => ∫ y in (0:ℝ)..t, d₁ F y
  have d1 (t : ℝ) (ht : 0 < t) : HasDerivAt s (d₁ F t) t :=
    intervalIntegral.integral_hasDerivAt_right (h1 0 t)
      (measurable_id.mul hm).aestronglyMeasurable.stronglyMeasurableAtFilter
      (continuousAt_id.mul (cp t ht))
  have ds (t : ℝ) (ht : 0 < t) : HasDerivAt (seed F) (-s t) t := by
    have d2 := intervalIntegral.integral_hasDerivAt_right (h2 0 t)
      ((measurable_id.pow_const 2).mul hm).aestronglyMeasurable.stronglyMeasurableAtFilter
      ((continuousAt_id.pow 2).mul (cp t ht))
    rw [funext (representation hC hf hb)]
    apply (d2.sub ((hasDerivAt_id t).mul (d1 t ht))).congr_deriv
    dsimp only [id_eq,d₁,d₂]
    ring
  have e : deriv (seed F) =ᶠ[𝓝 r] -s := by
    filter_upwards [Ioi_mem_nhds hr] with t ht using (ds t ht).deriv
  refine ⟨(ds r hr).differentiableAt,((d1 r hr).neg.congr_of_eventuallyEq e).congr_deriv ?_⟩
  simp [d₁,positivePart,hr]

#print axioms seed_ode
end HBL.TypeIIDynamicSelection.QuadraticPoissonEquation
