import HBL.V7.DotItem19.Item19PhysicalGreenClass
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm

noncomputable section
open Filter Set MeasureTheory
open scoped Topology
namespace HBL.V7.Item19
open HBL.Modulation.AffineTail

theorem physicalGreen_second_deriv (g : ℝ → ℝ) (hi : Integrable g halfLineMeasure) :
    ∀ᵐ r ∂halfLineMeasure, HasDerivAt (deriv (physicalGreen g)) (-g r) r := by
  let f := (Ioi (0 : ℝ)).indicator g
  have hf : Integrable f volume := (integrable_indicator_iff measurableSet_Ioi).2 hi
  have hrep (s : ℝ) (hs : 0 < s) :
      deriv (physicalGreen g) s = (∫ t, g t ∂halfLineMeasure) - ∫ t in 0..s, f t := by
    rw [(physicalGreen_hasDerivAt g hi s).deriv,intervalIntegral.integral_of_le hs.le]
    have hpart := setIntegral_union (μ := halfLineMeasure) (f := g)
      (s := Ioc 0 s) (t := Ioi s) (by simp [Set.disjoint_left]) measurableSet_Ioi
        hi.integrableOn hi.integrableOn
    have hu : Ioc (0 : ℝ) s ∪ Ioi s = Ioi 0 := by
      ext y
      simp only [mem_union,mem_Ioc,mem_Ioi]
      constructor
      · rintro (h|h)
        · exact h.1
        · exact hs.trans h
      · intro h
        by_cases h' : y ≤ s
        · exact Or.inl ⟨h,h'⟩
        · exact Or.inr (lt_of_not_ge h')
    rw [hu, show halfLineMeasure.restrict (Ioi 0) = halfLineMeasure by
      unfold halfLineMeasure
      rw [Measure.restrict_restrict measurableSet_Ioi,inter_self]] at hpart
    have hfpart : (∫ t in Ioc 0 s, f t) = ∫ t in Ioc 0 s, g t ∂halfLineMeasure := by
      rw [show halfLineMeasure.restrict (Ioc 0 s) = volume.restrict (Ioc 0 s) by
        unfold halfLineMeasure
        rw [Measure.restrict_restrict measurableSet_Ioc,
          inter_eq_left.mpr (fun t ht => ht.1)]]
      apply setIntegral_congr_fun measurableSet_Ioc
      intro t ht
      exact indicator_of_mem ht.1 g
    rw [hfpart,hpart]
    ring
  have hae := ae_mono (Measure.restrict_le_self (s := Ioi (0 : ℝ)))
    (LocallyIntegrable.ae_hasDerivAt_integral hf.locallyIntegrable)
  filter_upwards [hae, ae_restrict_mem (μ := volume) measurableSet_Ioi] with r hr hrpos
  have hr' : 0 < r := hrpos
  have hd := (hasDerivAt_const r (∫ t, g t ∂halfLineMeasure)).sub (hr 0)
  have he : (fun s => (∫ t, g t ∂halfLineMeasure) - ∫ t in 0..s, f t) =ᶠ[𝓝 r]
      deriv (physicalGreen g) := by
    filter_upwards [Ioi_mem_nhds hr'] with s hs using (hrep s hs).symm
  simpa only [zero_sub,show f r = g r from indicator_of_mem hrpos g] using hd.congr_of_eventuallyEq he.symm

#print axioms physicalGreen_second_deriv
end HBL.V7.Item19
