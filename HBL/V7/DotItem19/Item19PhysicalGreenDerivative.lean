import HBL.V7.DotItem19.Item19PhysicalGreenLimit
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

noncomputable section
open Set MeasureTheory Filter
open scoped Topology
namespace HBL.V7.Item19
open HBL.Modulation.AffineTail HBL.Modulation.Monopole

theorem physicalGreen_hasDerivAt (g : ℝ → ℝ) (hi : Integrable g halfLineMeasure) (r : ℝ) :
    HasDerivAt (physicalGreen g) (∫ ρ in Ioi r, g ρ ∂halfLineMeasure) r := by
  rw [← integral_indicator measurableSet_Ioi]
  unfold physicalGreen
  apply (hasDerivAt_integral_of_dominated_loc_of_lip
    (s := univ) (bound := fun ρ => ‖g ρ‖) univ_mem ?_ ?_ ?_ ?_ hi.norm ?_).2
  · exact Eventually.of_forall fun t =>
      (continuous_const.min continuous_id).aestronglyMeasurable.mul hi.aestronglyMeasurable
  · apply (hi.norm.const_mul |r|).mono'
      ((continuous_const.min continuous_id).aestronglyMeasurable.mul hi.aestronglyMeasurable)
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with ρ hρ
    change ‖min r ρ * g ρ‖ ≤ _
    rw [norm_mul, Real.norm_eq_abs (min r ρ)]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    by_cases hr : r ≤ ρ
    · rw [min_eq_left hr]
    · have hp : 0 < ρ := hρ
      rw [min_eq_right (le_of_not_ge hr), abs_of_pos hp, abs_of_pos (hp.trans (lt_of_not_ge hr))]
      exact (lt_of_not_ge hr).le
  · exact hi.aestronglyMeasurable.indicator measurableSet_Ioi
  · filter_upwards with ρ
    apply LipschitzOnWith.of_dist_le_mul
    intro x _ y _
    rw [Real.dist_eq, Real.dist_eq, ← sub_mul, abs_mul]
    rw [Real.coe_nnabs, abs_of_nonneg (norm_nonneg _)]
    change |min x ρ - min y ρ| * |g ρ| ≤ ‖g ρ‖ * |x-y|
    rw [Real.norm_eq_abs, mul_comm |g ρ|]
    apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
    exact (abs_min_sub_min_le_max x ρ y ρ).trans_eq (by simp)
  · have hn : ∀ᵐ ρ ∂halfLineMeasure, ρ ≠ r := by
      rw [ae_iff]
      simp
    filter_upwards [hn] with ρ hρ
    rcases lt_or_gt_of_ne hρ with hlo | hhi
    · rw [indicator_of_notMem (show ρ ∉ Ioi r from not_lt.mpr hlo.le)]
      exact (hasDerivAt_const r (ρ*g ρ)).congr_of_eventuallyEq (by
        filter_upwards [eventually_gt_nhds hlo] with t ht
        rw [min_eq_right ht.le])
    · rw [indicator_of_mem (show ρ ∈ Ioi r from hhi)]
      have hd : HasDerivAt (fun t : ℝ => t*g ρ) (g ρ) r := by
        simpa using (hasDerivAt_id r).mul_const (g ρ)
      exact hd.congr_of_eventuallyEq (by
        filter_upwards [eventually_lt_nhds hhi] with t ht
        rw [min_eq_left ht.le])

theorem physicalGreen_zero_slope (g : ℝ → ℝ) (hi : Integrable g halfLineMeasure) :
    Tendsto (deriv (physicalGreen g)) atTop (𝓝 0) := by
  refine (tendsto_integral_Ioi_zero (μ := halfLineMeasure) (f := g) tendsto_id).congr ?_
  intro r
  exact (physicalGreen_hasDerivAt g hi r).deriv.symm

#print axioms physicalGreen_hasDerivAt
#print axioms physicalGreen_zero_slope
end HBL.V7.Item19
