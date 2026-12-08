import HBL.V7.DotItem19.Item19GreenMoments
import Mathlib.MeasureTheory.Integral.DominatedConvergence

noncomputable section
open Set MeasureTheory Filter
open scoped Topology
namespace HBL.V7.Item19
open HBL.Modulation.AffineTail HBL.Modulation.Monopole

def physicalGreen (g : ℝ → ℝ) (r : ℝ) : ℝ :=
    ∫ ρ, min r ρ * g ρ ∂halfLineMeasure

theorem physicalGreen_zero (g : ℝ → ℝ) : physicalGreen g 0 = 0 := by
  unfold physicalGreen halfLineMeasure
  rw [setIntegral_congr_fun measurableSet_Ioi (g := fun _ => (0 : ℝ))]
  · simp
  · intro r hr
    change 0 < r at hr
    change min 0 r * g r = 0
    rw [min_eq_left hr.le, zero_mul]

theorem physicalGreen_tendsto_moment (g : ℝ → ℝ)
    (hi : Integrable g halfLineMeasure)
    (hm : Integrable (fun ρ => ρ*g ρ) halfLineMeasure) :
    Tendsto (physicalGreen g) atTop (𝓝 (∫ ρ, ρ*g ρ ∂halfLineMeasure)) := by
  unfold physicalGreen
  refine tendsto_integral_filter_of_dominated_convergence
    (fun ρ => ‖ρ*g ρ‖) ?_ ?_ hm.norm ?_
  · exact Eventually.of_forall fun r =>
      ((continuous_const.min continuous_id).aestronglyMeasurable).mul hi.aestronglyMeasurable
  · filter_upwards [eventually_ge_atTop (0:ℝ)] with r hr
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with ρ hρ
    have hρ' : 0 < ρ := hρ
    rw [norm_mul, norm_mul, Real.norm_of_nonneg (le_min hr hρ'.le),
      Real.norm_of_nonneg hρ'.le]
    exact mul_le_mul_of_nonneg_right (min_le_right _ _) (norm_nonneg _)
  · exact Eventually.of_forall fun ρ => tendsto_const_nhds.congr' (by
      filter_upwards [eventually_ge_atTop ρ] with r hr
      rw [min_eq_right hr])

theorem physicalGreen_weighted_source_limit (σ : ℝ) (hσ : 3/2 < σ)
    (g : ℝ → ℝ) (hg : InWeightedL2 σ g) :
    physicalGreen g 0 = 0 ∧
      Tendsto (physicalGreen g) atTop (𝓝 (∫ ρ, ρ*g ρ ∂halfLineMeasure)) := by
  obtain ⟨h0,h1⟩ := physical_source_integrable_and_first_moment σ hσ g hg
  exact ⟨physicalGreen_zero g,physicalGreen_tendsto_moment g h0 h1⟩

#print axioms physicalGreen_weighted_source_limit
end HBL.V7.Item19
