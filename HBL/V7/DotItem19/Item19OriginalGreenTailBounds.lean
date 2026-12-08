import HBL.V7.DotItem19.Item19ExactTailHolder

noncomputable section
open Set MeasureTheory
namespace HBL.V7.Item19
open HBL.Modulation.AffineTail HBL.Modulation.Monopole

theorem physicalGreen_derivative_sharp_bound (σ : ℝ) (hσ : 3/2 < σ)
    (g : ℝ → ℝ) (hg : InWeightedL2 σ g) {r : ℝ} (hr : 0 < r) :
    |deriv (physicalGreen g) r| ≤
      (r^(1/2-σ) / Real.sqrt (2*σ-1))*sourceTailNorm σ g r := by
  have hi := (physical_source_integrable_and_first_moment σ hσ g hg).1
  rw [(physicalGreen_hasDerivAt g hi r).deriv]
  have hμ : halfLineMeasure.restrict (Ioi r) = volume.restrict (Ioi r) := by
    rw [halfLineMeasure,Measure.restrict_restrict measurableSet_Ioi,
      inter_eq_left.mpr (Ioi_subset_Ioi hr.le)]
  rw [hμ]
  calc
    _ ≤ ∫ t in Ioi r, |g t| := abs_integral_le_integral_abs
    _ ≤ _ := by
      simpa using absolute_moment_tail_bound σ 0 (by linarith) hσ g hg hr

theorem physicalGreen_moment_sharp_bound (σ : ℝ) (hσ : 3/2 < σ)
    (g : ℝ → ℝ) (hg : InWeightedL2 σ g) {r : ℝ} (hr : 0 < r) :
    |physicalGreen g r - (∫ t, t*g t ∂halfLineMeasure)| ≤
      (r^(3/2-σ) / Real.sqrt (2*σ-3))*sourceTailNorm σ g r := by
  obtain ⟨hi,hm⟩ := physical_source_integrable_and_first_moment σ hσ g hg
  have hsplit : (∫ t in Iic r, t*g t ∂halfLineMeasure) +
      (∫ t in Ioi r, t*g t ∂halfLineMeasure) = ∫ t, t*g t ∂halfLineMeasure := by
    simpa only [compl_Iic] using integral_add_compl measurableSet_Iic hm
  have hμ : halfLineMeasure.restrict (Ioi r) = volume.restrict (Ioi r) := by
    rw [halfLineMeasure,Measure.restrict_restrict measurableSet_Ioi,
      inter_eq_left.mpr (Ioi_subset_Ioi hr.le)]
  rw [physicalGreen_split g hi r hr.le, ← hsplit,
    add_sub_add_left_eq_sub, ← integral_const_mul,
    ← integral_sub (hi.integrableOn.const_mul r) hm.integrableOn, hμ]
  have hi' : Integrable (fun t => t*g t) (volume.restrict (Ioi r)) := by
    rw [← hμ]
    exact hm.integrableOn
  have hj : Integrable (fun t => r*g t - t*g t) (volume.restrict (Ioi r)) := by
    rw [← hμ]
    exact (hi.integrableOn.const_mul r).sub hm.integrableOn
  calc
    _ ≤ ∫ t in Ioi r, |r*g t-t*g t| := abs_integral_le_integral_abs
    _ ≤ ∫ t in Ioi r, |t*g t| := by
      apply integral_mono_ae hj.abs hi'.abs
      filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with t ht
      have hp : r < t := ht
      rw [← sub_mul, abs_mul, abs_mul, abs_of_nonpos (sub_nonpos.mpr hp.le),
        abs_of_nonneg (hr.trans hp).le]
      exact mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
    _ ≤ _ := by
      convert absolute_moment_tail_bound σ 1 (by linarith) hσ g hg hr using 1
      · simp
      · rw [show (1:ℝ)+1/2-σ=3/2-σ by ring,show 2*σ-2*1-1=2*σ-3 by ring]

#print axioms physicalGreen_derivative_sharp_bound
#print axioms physicalGreen_moment_sharp_bound
end HBL.V7.Item19
