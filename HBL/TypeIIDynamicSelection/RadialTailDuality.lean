import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic

/-! Fubini duality for the positive-ray primitive and the integral from a
radius to infinity. Absolute integrability is required only of the weighted
input, allowing infinite physical mass for the stationary state. -/
noncomputable section
open MeasureTheory Set Filter
namespace HBL.TypeIIDynamicSelection.RadialTailDuality
private abbrev μ : Measure ℝ := volume.restrict (Ioi 0)

/-- The adjoint of the primitive along the positive ray is the tail integral. -/
theorem tail_pair {k u J : ℝ → ℝ} (mk : Measurable k) (mu : Measurable u)
    (hk : ∀ r : ℝ, 0<r → 0≤k r)
    (tail : ∀ s : ℝ, 0<s → IntegrableOn k (Ioi s) ∧ (∫r in Ioi s, k r)=J s)
    (weighted : Integrable (fun s => J s*|u s|) μ) :
    Integrable (fun r => k r*(∫s in Ioc 0 r, u s)) μ ∧
      (∫ r, k r*(∫s in Ioc 0 r, u s) ∂μ)=(∫s, J s*u s ∂μ) := by
  let A := fun z : ℝ × ℝ => if z.1<z.2 then k z.2*u z.1 else 0
  have mA : Measurable A := ((mk.comp measurable_snd).mul (mu.comp measurable_fst)).ite
    (measurableSet_lt measurable_fst measurable_snd) measurable_const
  have pos : ∀ᵐ r : ℝ ∂μ, 0<r := ae_restrict_mem measurableSet_Ioi
  have inter (s : ℝ) (hs : 0<s) : (Ioi s) ∩ Ioi 0=Ioi s :=
    inter_eq_left.mpr (Ioi_subset_Ioi hs.le)
  have row (s c : ℝ) (hs : 0<s) :
      Integrable (fun r : ℝ => if s<r then k r*c else 0) μ ∧
      (∫ r : ℝ, (if s<r then k r*c else 0) ∂μ)=J s*c := by
    change Integrable ((Ioi s).indicator fun r => k r*c) μ ∧ _
    have h := (tail s hs).1.mul_const c
    constructor
    · rw [integrable_indicator_iff measurableSet_Ioi]
      unfold IntegrableOn
      rw [Measure.restrict_restrict measurableSet_Ioi,inter s hs]
      exact h
    · change (∫ r, (Ioi s).indicator (fun y => k y*c) r ∂μ)=_
      rw [integral_indicator measurableSet_Ioi,Measure.restrict_restrict measurableSet_Ioi,
        inter s hs,integral_mul_const,(tail s hs).2]
  have iA : Integrable A (μ.prod μ) := by
    apply (integrable_prod_iff mA.aestronglyMeasurable).2
    refine ⟨pos.mono fun s hs => (row s (u s) hs).1, weighted.congr ?_⟩
    filter_upwards [pos] with s hs
    rw [← (row s |u s| hs).2]
    apply integral_congr_ae
    filter_upwards [pos] with r hr
    by_cases h : s<r
    · simp [A,h,Real.norm_eq_abs,abs_of_nonneg (hk r hr)]
    · simp [A,h]
  have col (r : ℝ) :
      (∫s, A (s,r) ∂μ)=k r*(∫s in Ioc 0 r, u s) := by
    change (∫s, (Iio r).indicator (fun x => k r*u x) s ∂μ)=_
    rw [integral_indicator measurableSet_Iio,Measure.restrict_restrict measurableSet_Iio,
      inter_comm,Ioi_inter_Iio,integral_const_mul,integral_Ioc_eq_integral_Ioo]
  have he := integral_prod_symm A iA
  rw [integral_prod A iA] at he
  rw [integral_congr_ae (pos.mono fun s hs => (row s (u s) hs).2)] at he
  exact ⟨iA.integral_prod_right.congr (Eventually.of_forall col),by simpa only [col] using he.symm⟩

#print axioms tail_pair
end HBL.TypeIIDynamicSelection.RadialTailDuality
