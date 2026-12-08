import HBL.V7.DotItem19.Item19OriginalGreenTailBounds
import HBL.L2KernelPointwise
import HBL.WeightedSourceFredholmSolution

noncomputable section
open Filter MeasureTheory
namespace HBL.V7.Item19
open HBL.Modulation.AffineTail HBL.Modulation.Monopole HBL.L2Kernel

theorem actual_source_Green_representative (σ : ℝ) (hσ : 1 < σ)
    (F : ℝ → ℝ) (hF : InWeightedL2 σ F) :
    (weightedSourceFredholmRightHandSide σ hσ F hF : ℝ → ℝ) =ᵐ[halfLineMeasure]
      fun r => (1+r^2)⁻¹ * physicalGreen F r := by
  unfold weightedSourceFredholmRightHandSide weightedSourceGreenOperator weightedSourceGreenKernelL2
  refine (operator_toLp_ae_eq_integral _ _
    (weightedSourceDataL2 σ F hF)).trans ?_
  filter_upwards with r
  rw [physicalGreen, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [weightedSourceDataL2_ae σ F hF] with t ht
  rw [ht]
  change min r t * (1+r^2)⁻¹ * affineJapaneseDecay σ t *
    (affineJapaneseWeight σ t*F t) = (1+r^2)⁻¹*(min r t*F t)
  calc
    _ = (affineJapaneseDecay σ t*affineJapaneseWeight σ t) *
        ((1+r^2)⁻¹*(min r t*F t)) := by ring
    _ = _ := by rw [affineJapaneseDecay_mul_weight,one_mul]

theorem actual_free_Green_representative (f : RealL2 halfLineMeasure) :
    (weightedFreeGreenOperator f : ℝ → ℝ) =ᵐ[halfLineMeasure]
      fun r => (1+r^2)⁻¹ * physicalGreen (fun t => (1+t^2)⁻¹ * f t) r := by
  unfold weightedFreeGreenOperator weightedFreeGreenL2
  refine (operator_toLp_ae_eq_integral _ _ f).trans ?_
  filter_upwards with r
  rw [physicalGreen, ← integral_const_mul]
  apply integral_congr_ae
  exact Eventually.of_forall fun t => by unfold weightedFreeGreen; ring

#print axioms actual_source_Green_representative
#print axioms actual_free_Green_representative
end HBL.V7.Item19
