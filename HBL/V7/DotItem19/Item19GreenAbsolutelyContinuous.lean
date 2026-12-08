import HBL.V7.DotItem19.Item19TwoChannelReverse
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm

noncomputable section
open Filter Set MeasureTheory
open scoped Topology
namespace HBL.V7.Item19
open HBL.Modulation.AffineTail

theorem physicalGreen_deriv_AC (g : ℝ → ℝ) (hi : Integrable g halfLineMeasure)
    (a b : ℝ) (ha : 0 < a) (hab : a ≤ b) :
    AbsolutelyContinuousOnInterval (deriv (physicalGreen g)) a b := by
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
  have haI : IntervalIntegrable f volume a b := hf.intervalIntegrable
  have hu := haI.absolutelyContinuousOnInterval_intervalIntegral (c := a) (by rw [Set.uIcc_of_le hab]; exact ⟨le_rfl,hab⟩)
  let K := (∫ t, g t ∂halfLineMeasure) - ∫ t in 0..a, f t
  have hk : AbsolutelyContinuousOnInterval (fun _ : ℝ => K) a b :=
    (LipschitzWith.const K : LipschitzWith 0 (fun _ : ℝ => K)).lipschitzOnWith.absolutelyContinuousOnInterval
  have hv := hk.sub hu
  apply hv.congr
  intro s hs
  rw [Set.uIcc_of_le hab] at hs
  change K - (∫ t in a..s, f t) = deriv (physicalGreen g) s
  rw [hrep s (ha.trans_le hs.1), ← intervalIntegral.integral_add_adjacent_intervals (hf.intervalIntegrable (a := 0) (b := a)) (hf.intervalIntegrable (a := a) (b := s))]
  dsimp only [K]
  ring

theorem physicalGreen_zeroSlopeDirichlet (g : ℝ → ℝ) (hi : Integrable g halfLineMeasure) :
    ZeroSlopeDirichlet (physicalGreen g) :=
  ⟨fun r _ => (physicalGreen_hasDerivAt g hi r).differentiableAt.differentiableWithinAt,
    (physicalGreen_hasDerivAt g hi 0).continuousAt.continuousWithinAt,
    physicalGreen_zero g, physicalGreen_deriv_AC g hi, physicalGreen_zero_slope g hi⟩

#print axioms physicalGreen_deriv_AC
#print axioms physicalGreen_zeroSlopeDirichlet
end HBL.V7.Item19
