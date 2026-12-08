import HBL.V7.DotItem19.Item19PhysicalGreenDerivative

noncomputable section
open Set MeasureTheory Filter
open scoped Topology
namespace HBL.V7.Item19
open HBL.Modulation.AffineTail HBL.Modulation.Monopole

theorem physicalGreen_mem_weighted (g : ℝ → ℝ) (hi : Integrable g halfLineMeasure)
    (hm : Integrable (fun ρ => ρ*g ρ) halfLineMeasure)
    (σ : ℝ) (hσ : 1/2 < σ) :
    InWeightedL2 (-σ) (physicalGreen g) := by
  let B := ∫ ρ, ‖ρ*g ρ‖ ∂halfLineMeasure
  have hB : 0 ≤ B := integral_nonneg fun _ => norm_nonneg _
  have hc : Continuous (physicalGreen g) :=
    continuous_iff_continuousAt.2 fun r => (physicalGreen_hasDerivAt g hi r).continuousAt
  unfold InWeightedL2
  have hEq : affineJapaneseWeight (-σ) = affineJapaneseDecay σ := by
    funext r
    unfold affineJapaneseWeight affineJapaneseDecay
    congr 1
  rw [hEq]
  refine ((affineJapaneseDecay_memLp_two σ hσ).const_mul B).mono'
    ((affineJapaneseDecay_continuous σ).mul hc).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with r hr
  have hpos : 0 < r := hr
  have hb : ‖physicalGreen g r‖ ≤ B := by
    unfold physicalGreen B
    refine (norm_integral_le_integral_norm _).trans ?_
    have hmeas : AEStronglyMeasurable (fun ρ => min r ρ*g ρ) halfLineMeasure := ((continuous_const.min continuous_id).aestronglyMeasurable).mul
      (μ := halfLineMeasure) hi.aestronglyMeasurable
    have hp : ∀ᵐ ρ ∂halfLineMeasure, ‖min r ρ*g ρ‖ ≤ ‖ρ*g ρ‖ := by
      filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with ρ hρ
      have hρ' : 0 < ρ := hρ
      rw [norm_mul, norm_mul, Real.norm_of_nonneg (le_min hpos.le hρ'.le),
        Real.norm_of_nonneg hρ'.le]
      exact mul_le_mul_of_nonneg_right (min_le_right _ _) (norm_nonneg _)
    exact integral_mono_ae (hm.norm.mono' hmeas.norm (by simpa using hp)) hm.norm hp
  have hp : 0 ≤ affineJapaneseDecay σ r := by unfold affineJapaneseDecay; positivity
  simp only [norm_mul, Real.norm_of_nonneg hp]
  exact (mul_le_mul_of_nonneg_left hb hp).trans_eq (mul_comm _ _)

#print axioms physicalGreen_mem_weighted
end HBL.V7.Item19
