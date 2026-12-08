import HBL.V7.DotItem19.Item19PlusAnyRepresentative
import HBL.V7.DotItem19.Item19GreenAbsolutelyContinuous

noncomputable section
open Filter MeasureTheory
namespace HBL.V7.Item19
open HBL.Modulation.AffineTail HBL.Modulation.Monopole HBL.L2Kernel

theorem plus_original_normalized_exists_unique_ae
    (σ : ℝ) (hσlo : 3/2 < σ) (hσhi : σ ≤ 2)
    (F ζ : ℝ → ℝ) (hF : InWeightedL2 σ F)
    (hcharge : channelPairing HartreeChannel.plus F = 0)
    (hc : Continuous ζ) (hs : HasCompactSupport ζ)
    (hζ : (∫ r, ζ r*resonancePlus r ∂halfLineMeasure) ≠ 0) :
    ∃ h : ℝ → ℝ, ZeroSlopeDirichlet h ∧ InWeightedL2 (-σ) h ∧
      (hPlusApply h =ᵐ[halfLineMeasure] F) ∧
      (∫ r, ζ r*h r ∂halfLineMeasure) = 0 ∧
      ∀ k : ℝ → ℝ, ZeroSlopeDirichlet k → InWeightedL2 (-σ) k →
        (hPlusApply k =ᵐ[halfLineMeasure] F) →
        (∫ r, ζ r*k r ∂halfLineMeasure) = 0 → h =ᵐ[halfLineMeasure] k := by
  obtain ⟨u,⟨he,hz⟩,_⟩ := plus_weighted_exact_test_unique σ (by linarith) F ζ hF hcharge hc hs hζ
  let g := undress (weightedPotentialOperator u) + F
  let h := physicalGreen g
  obtain ⟨hg,hu⟩ := plus_Fredholm_any_physical_representative σ hσlo hσhi F hF u he
  obtain ⟨hode,_,_,hw⟩ := plus_Fredholm_any_original_equation σ hσlo hσhi F hF u he
  have hi := (physical_source_integrable_and_first_moment σ hσlo g hg).1
  have hb : ZeroSlopeDirichlet h := physicalGreen_zeroSlopeDirichlet g hi
  have hn : (∫ r, ζ r*h r ∂halfLineMeasure) = 0 :=
    (physicalTestFunctional_eval ζ hc hs u h hu).symm.trans hz
  refine ⟨h,hb,hw,hode,hn,?_⟩
  intro k hbk hwk hok hnk
  exact plus_original_normalized_uniqueness σ hσlo hσhi F ζ h k hF hcharge hc hs hζ
    hw hwk hb hbk hode hok hn hnk

theorem minus_original_normalized_exists_unique_ae
    (σ : ℝ) (hσlo : 3/2 < σ) (hσhi : σ ≤ 2)
    (F ζ : ℝ → ℝ) (hF : InWeightedL2 σ F)
    (hcharge : channelPairing HartreeChannel.minus F = 0)
    (hc : Continuous ζ) (hs : HasCompactSupport ζ)
    (hζ : (∫ r, ζ r*resonanceMinus r ∂halfLineMeasure) ≠ 0) :
    ∃ h : ℝ → ℝ, ZeroSlopeDirichlet h ∧ InWeightedL2 (-σ) h ∧
      (hMinusApply h =ᵐ[halfLineMeasure] F) ∧
      (∫ r, ζ r*h r ∂halfLineMeasure) = 0 ∧
      ∀ k : ℝ → ℝ, ZeroSlopeDirichlet k → InWeightedL2 (-σ) k →
        (hMinusApply k =ᵐ[halfLineMeasure] F) →
        (∫ r, ζ r*k r ∂halfLineMeasure) = 0 → h =ᵐ[halfLineMeasure] k := by
  obtain ⟨u,⟨he,hz⟩,_⟩ := minus_weighted_exact_test_unique σ (by linarith) F ζ hF hcharge hc hs hζ
  let g := undress (((3 : ℝ) • u)) + F
  let h := physicalGreen g
  obtain ⟨hg,hu⟩ := phase_Fredholm_physical_representative σ hσlo hσhi F hF u he
  obtain ⟨hode,_,_,hw⟩ := minus_Fredholm_original_equation σ hσlo hσhi F hF u he
  have hi := (physical_source_integrable_and_first_moment σ hσlo g hg).1
  have hb : ZeroSlopeDirichlet h := physicalGreen_zeroSlopeDirichlet g hi
  have hn : (∫ r, ζ r*h r ∂halfLineMeasure) = 0 :=
    (physicalTestFunctional_eval ζ hc hs u h hu).symm.trans hz
  refine ⟨h,hb,hw,hode,hn,?_⟩
  intro k hbk hwk hok hnk
  exact minus_original_normalized_uniqueness σ hσlo hσhi F ζ h k hF hcharge hc hs hζ
    hw hwk hb hbk hode hok hn hnk

#print axioms plus_original_normalized_exists_unique_ae
#print axioms minus_original_normalized_exists_unique_ae
end HBL.V7.Item19
