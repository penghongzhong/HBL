import HBL.V7.DotItem19.Item19PhysicalGreenClass
noncomputable section
open Set MeasureTheory Filter
open scoped Topology
namespace HBL.V7.Item19
open HBL.Modulation.AffineTail HBL.Modulation.Monopole

theorem physicalGreen_split (g : ℝ → ℝ) (hi : Integrable g halfLineMeasure)
    (r : ℝ) (hr : 0 ≤ r) :
    physicalGreen g r =
      (∫ ρ in Iic r, ρ*g ρ ∂halfLineMeasure) +
      r*(∫ ρ in Ioi r, g ρ ∂halfLineMeasure) := by
  have hm : Integrable (fun ρ => min r ρ * g ρ) halfLineMeasure := by
    apply (hi.norm.const_mul r).mono'
      ((continuous_const.min continuous_id).aestronglyMeasurable.mul hi.aestronglyMeasurable)
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with ρ hρ
    have hpos : 0 < ρ := hρ
    change ‖min r ρ * g ρ‖ ≤ r * ‖g ρ‖
    rw [norm_mul,Real.norm_of_nonneg (le_min hr hpos.le)]
    exact mul_le_mul_of_nonneg_right (min_le_left _ _) (norm_nonneg _)
  unfold physicalGreen
  rw [← integral_add_compl measurableSet_Iic hm, compl_Iic, ← integral_const_mul]
  congr 1
  · apply setIntegral_congr_fun measurableSet_Iic
    intro ρ hρ
    change min r ρ*g ρ = ρ*g ρ
    exact congrArg (· * g ρ) (min_eq_right hρ)
  · apply setIntegral_congr_fun measurableSet_Ioi
    intro ρ hρ
    change min r ρ*g ρ = r*g ρ
    exact congrArg (· * g ρ) (min_eq_left (mem_Ioi.mp hρ).le)
#print axioms physicalGreen_split
end HBL.V7.Item19
