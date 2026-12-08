import HBL.V7.DotItem19.Item19ActualFredholmLift
import HBL.WeightedPhaseAffineFredholmTerminal

noncomputable section
open Filter MeasureTheory
namespace HBL.V7.Item19
open HBL.Modulation.AffineTail HBL.Modulation.Monopole HBL.L2Kernel

theorem phase_Fredholm_physical_representative
    (σ : ℝ) (hσlo : 3/2 < σ) (hσhi : σ ≤ 2)
    (F : ℝ → ℝ) (hF : InWeightedL2 σ F)
    (x : RealL2 halfLineMeasure)
    (hx : (1 - weightedPhaseBirman) x =
      weightedSourceFredholmRightHandSide σ (by linarith) F hF) :
    let g := undress ((3 : ℝ) • x) + F
    InWeightedL2 σ g ∧
    (x : ℝ → ℝ) =ᵐ[halfLineMeasure] (fun r => (1+r^2)⁻¹ * physicalGreen g r) := by
  let P := undress ((3 : ℝ) • x)
  have hP : InWeightedL2 σ P := undress_weighted _ _ hσhi
  have hg : InWeightedL2 σ (P+F) := by
    unfold InWeightedL2
    convert hP.add hF using 1
    funext t
    simp only [Pi.add_apply,mul_add]
  have hi := (physical_source_integrable_and_first_moment σ hσlo P hP).1
  have hj := (physical_source_integrable_and_first_moment σ hσlo F hF).1
  have hmerge (r : ℝ) (hr : 0 ≤ r) :
      physicalGreen (P+F) r = physicalGreen P r + physicalGreen F r := by
    have row (u : ℝ → ℝ) (hu : Integrable u halfLineMeasure) :
        Integrable (fun t => min r t*u t) halfLineMeasure := by
      apply (hu.norm.const_mul r).mono'
        ((continuous_const.min continuous_id).aestronglyMeasurable.mul hu.aestronglyMeasurable)
      filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with t ht
      have ht' : 0 < t := ht
      change ‖min r t * u t‖ ≤ r*‖u t‖
      rw [norm_mul,Real.norm_of_nonneg (le_min hr ht'.le)]
      exact mul_le_mul_of_nonneg_right (min_le_left _ _) (norm_nonneg _)
    unfold physicalGreen
    simp only [Pi.add_apply,mul_add]
    exact integral_add (row P hi) (row F hj)
  change x - (3 : ℝ) • weightedFreeGreenOperator x =
      weightedSourceFredholmRightHandSide σ (by linarith) F hF at hx
  have he : x = weightedFreeGreenOperator ((3 : ℝ) • x) +
      weightedSourceFredholmRightHandSide σ (by linarith) F hF := by
    rw [map_smul,add_comm]
    exact sub_eq_iff_eq_add.mp hx
  dsimp only
  refine ⟨hg,?_⟩
  change (x : ℝ → ℝ) =ᵐ[halfLineMeasure] (fun r => (1+r^2)⁻¹ * physicalGreen (P+F) r)
  calc
    _ =ᵐ[halfLineMeasure]
      (weightedFreeGreenOperator ((3 : ℝ) • x) : ℝ → ℝ) +
        (weightedSourceFredholmRightHandSide σ (by linarith) F hF : ℝ → ℝ) :=
        he ▸ Lp.coeFn_add _ _
    _ =ᵐ[halfLineMeasure] _ := by
      filter_upwards [actual_free_Green_representative ((3 : ℝ) • x),
        actual_source_Green_representative σ (by linarith) F hF,
        ae_restrict_mem (μ := volume) measurableSet_Ioi] with r h1 h2 hr
      have hr' : 0 < r := hr
      rw [Pi.add_apply,h1,h2,hmerge r hr'.le,mul_add]
      rfl

theorem actual_minus_undress (x : RealL2 halfLineMeasure) (h : ℝ → ℝ)
    (hx : (x : ℝ → ℝ) =ᵐ[halfLineMeasure] fun t => (1+t^2)⁻¹ * h t) :
    undress ((3 : ℝ) • x) =ᵐ[halfLineMeasure] fun r => potential r * h r := by
  filter_upwards [Lp.coeFn_smul (3 : ℝ) x, hx] with r hs hr
  change ((3 : ℝ) • x) r = 3 * x r at hs
  rw [undress,hs,hr,potential,div_eq_mul_inv,← inv_pow]
  ring

#print axioms phase_Fredholm_physical_representative
#print axioms actual_minus_undress
end HBL.V7.Item19
