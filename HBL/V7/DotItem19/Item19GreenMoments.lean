import HBL.V7.DotItem19.Item19ExactWeightedGreen
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

noncomputable section
open Set MeasureTheory Filter
open scoped Topology
namespace HBL.V7.Item19
open HBL.Modulation.AffineTail HBL.Modulation.Monopole

theorem moment_decay_memLp_two (σ : ℝ) (hσ : 3/2 < σ) :
    MemLp (fun r => r * affineJapaneseDecay σ r) 2 halfLineMeasure := by
  have hm : Continuous (fun r => r * affineJapaneseDecay σ r) :=
    continuous_id.mul (affineJapaneseDecay_continuous σ)
  apply (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).2
  have hh : (Module.finrank ℝ ℝ : ℝ) < 2*σ-2 := by
    rw [Module.finrank_self]; norm_num; linarith
  have h := integrable_rpow_neg_one_add_norm_sq (E := ℝ) (μ := volume) hh
  have h' : Integrable (fun r : ℝ => (1+r^2)^(1-σ)) := by
    convert h using 1
    funext r
    rw [Real.norm_eq_abs, sq_abs]
    congr 1
    ring
  apply h'.integrableOn.mono' (hm.pow 2).aestronglyMeasurable
  filter_upwards with r
  change ‖(r * affineJapaneseDecay σ r)^2‖ ≤ _
  rw [Real.norm_of_nonneg (sq_nonneg _), mul_pow, affineJapaneseDecay_sq]
  rw [sub_eq_add_neg, Real.rpow_add (by positivity), Real.rpow_one]
  exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)

theorem physical_source_integrable_and_first_moment (σ : ℝ) (hσ : 3/2 < σ)
    (g : ℝ → ℝ) (hg : InWeightedL2 σ g) :
    Integrable g halfLineMeasure ∧ Integrable (fun r => r*g r) halfLineMeasure := by
  have h0 := (affineJapaneseDecay_memLp_two σ (by linarith)).integrable_mul hg
  have h1 := (moment_decay_memLp_two σ hσ).integrable_mul hg
  constructor
  · convert h0 using 1
    funext r
    simp only [Pi.mul_apply]
    rw [← mul_assoc, affineJapaneseDecay_mul_weight, one_mul]
  · convert h1 using 1
    funext r
    simp only [Pi.mul_apply]
    rw [mul_assoc, ← mul_assoc (affineJapaneseDecay σ r),
      affineJapaneseDecay_mul_weight, one_mul]

#print axioms physical_source_integrable_and_first_moment
end HBL.V7.Item19
