import HBL.V7.DotItem19.Item19PhysicalGreenSplit
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

noncomputable section
open Set MeasureTheory Filter
open scoped Topology
namespace HBL.V7.Item19
open HBL.Modulation.AffineTail HBL.Modulation.Monopole

def sourceTailNorm (σ : ℝ) (g : ℝ → ℝ) (r : ℝ) :=
  Real.sqrt (∫ t in Ioi r, (affineJapaneseWeight σ t*g t)^2)

theorem absolute_moment_tail_bound (σ a : ℝ) (hσ : a+1/2 < σ) (hσmain : 3/2 < σ)
    (g : ℝ → ℝ) (hg : InWeightedL2 σ g) {r : ℝ} (hr : 0 < r) :
    (∫ t in Ioi r, |t^a*g t|) ≤
      (r^(a+1/2-σ) / Real.sqrt (2*σ-2*a-1)) * sourceTailNorm σ g r := by
  let μ := volume.restrict (Ioi r)
  let f : ℝ → ℝ := fun t => t^(a-σ)
  let G : ℝ → ℝ := fun t => affineJapaneseWeight σ t*g t
  have hfmeas : AEStronglyMeasurable f μ := by
    have hm : Measurable f := measurable_id.pow_const _
    exact hm.aestronglyMeasurable
  have hfi : Integrable (fun t => f t^2) μ := by
    refine (integrableOn_Ioi_rpow_of_lt (a := 2*(a-σ)) (by linarith) hr).congr ?_
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with t ht
    have ht' : 0 < t := hr.trans (mem_Ioi.mp ht)
    change t^(2*(a-σ)) = (t^(a-σ))^2
    rw [mul_comm 2, Real.rpow_mul ht'.le, Real.rpow_two]
  have hf : MemLp f 2 μ := (memLp_two_iff_integrable_sq hfmeas).2 hfi
  have hG : MemLp G 2 μ := by
    exact hg.mono_measure (Measure.restrict_mono (Ioi_subset_Ioi hr.le) le_rfl)
  have hdom : ∀ᵐ t ∂μ, |t^a*g t| ≤ ‖f t‖*‖G t‖ := by
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with t ht
    have ht' : 0 < t := hr.trans (mem_Ioi.mp ht)
    have hh : t^σ ≤ affineJapaneseWeight σ t := by
      unfold affineJapaneseWeight
      have he : t^σ = (t^2)^(σ/2) := by
        rw [← Real.rpow_two t, ← Real.rpow_mul ht'.le]
        congr 1
        ring
      rw [he]
      exact Real.rpow_le_rpow (by positivity) (by linarith) (by linarith)
    rw [abs_mul,abs_of_nonneg (Real.rpow_nonneg ht'.le _)]
    change t^a*|g t| ≤ ‖t^(a-σ)‖*‖affineJapaneseWeight σ t*g t‖
    rw [Real.norm_of_nonneg (Real.rpow_nonneg ht'.le _),norm_mul,
      Real.norm_of_nonneg (by unfold affineJapaneseWeight; positivity), Real.norm_eq_abs,
      ← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
    calc
      t^a = t^(a-σ)*t^σ := by rw [← Real.rpow_add ht']; congr 1; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hh (Real.rpow_nonneg ht'.le _)
  have hmul : Integrable (fun t => ‖f t‖*‖G t‖) μ := hf.norm.integrable_mul hG.norm
  have hm : AEStronglyMeasurable (fun t => |t^a*g t|) μ := by
    have ht : AEStronglyMeasurable (fun t : ℝ => t^a) μ := (measurable_id.pow_const _).aestronglyMeasurable
    have hgm := ((physical_source_integrable_and_first_moment σ hσmain g hg).1
      |>.mono_measure (Measure.restrict_mono (Ioi_subset_Ioi hr.le) le_rfl)).aestronglyMeasurable
    simpa only [Pi.mul_apply,Real.norm_eq_abs] using (ht.mul hgm).norm
  have hi := hmul.mono' hm (hdom.mono fun t h => by simpa only [Real.norm_eq_abs, abs_abs] using h)
  have hc := integral_mul_norm_le_Lp_mul_Lq (μ := μ) Real.HolderConjugate.two_two
    (f := f) (g := G) (by simpa using hf) (by simpa using hG)
  have he : (∫ t, ‖f t‖ ^ (2:ℝ) ∂μ) =
      r^(2*(a+1/2-σ))/(2*σ-2*a-1) := by
    have heq : (∫ t, ‖f t‖ ^ (2:ℝ) ∂μ) = ∫ t in Ioi r, t^(2*(a-σ)) := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with t ht
      have hp : 0 < t := hr.trans (mem_Ioi.mp ht)
      rw [show f t = t^(a-σ) from rfl,Real.norm_of_nonneg (Real.rpow_nonneg hp.le _),
        ← Real.rpow_mul hp.le,mul_comm (a-σ) 2]
    rw [heq,integral_Ioi_rpow_of_lt (by linarith) hr]
    rw [show 2*(a-σ)+1 = 2*(a+1/2-σ) by ring,
      show 2*σ-2*a-1 = -(2*(a+1/2-σ)) by ring]
    simp only [div_neg,neg_div]
  calc
    _ ≤ ∫ t, ‖f t‖*‖G t‖ ∂μ := integral_mono_ae hi hmul hdom
    _ ≤ _ := by
      rw [← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow, he,Real.sqrt_div (by positivity),
        mul_comm (2:ℝ) (a+1/2-σ),Real.rpow_mul hr.le,Real.rpow_two,
        Real.sqrt_sq (by positivity)] at hc
      simpa only [sourceTailNorm,μ,G,Real.rpow_two,Real.norm_eq_abs,sq_abs] using hc

#print axioms absolute_moment_tail_bound
end HBL.V7.Item19
