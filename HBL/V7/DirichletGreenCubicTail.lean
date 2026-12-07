import HBL.InnerReconstruction.GreenFirstMomentTrace
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

noncomputable section
open MeasureTheory Set Filter
open scoped Topology
namespace HBL.V7.DirichletGreenCubicTail
open HBL.Modulation.Monopole HBL.Modulation.AffineTail

/-- Exact positive first-moment defect for the same Dirichlet Green
representative used by the normalized inverse. -/
theorem green_firstMoment_defect (g : ℝ → ℝ)
    (hg : Integrable g halfLineMeasure)
    (hm : Integrable (fun t => t*g t) halfLineMeasure) (r : ℝ) :
    (∫ t, t*g t ∂halfLineMeasure) - halfLineMinGreen g r =
      ∫ t in Ioi r, (t-r)*g t ∂halfLineMeasure := by
  change (∫ t, t*g t ∂halfLineMeasure) -
    (∫ t, min r t*g t ∂halfLineMeasure) = _
  rw [← integral_sub hm (halfLineMinGreen_kernel_integrable g hg r)]
  calc
    _ = ∫ t, (Ioi r).indicator (fun s => (s-r)*g s) t ∂halfLineMeasure := by
      apply integral_congr_ae
      filter_upwards with t
      change t*g t - min r t*g t = (Ioi r).indicator (fun s => (s-r)*g s) t
      by_cases ht : r < t
      · rw [indicator_of_mem (show t ∈ Ioi r from ht), min_eq_left ht.le]
        ring
      · rw [indicator_of_notMem (show t ∉ Ioi r from ht), min_eq_right (le_of_not_gt ht)]
        ring
    _ = _ := integral_indicator measurableSet_Ioi

private theorem tail_measure {r : ℝ} (hr : 0 ≤ r) :
    halfLineMeasure.restrict (Ioi r) = volume.restrict (Ioi r) := by
  unfold halfLineMeasure
  exact Measure.restrict_restrict_of_subset (Ioi_subset_Ioi hr)

private theorem invcube_eq_rpow {t : ℝ} (ht : 0 < t) :
    (t ^ 3)⁻¹ = t ^ (-3 : ℝ) := by
  rw [show (-3 : ℝ) = -(3 : ℝ) by norm_num, Real.rpow_neg ht.le]
  norm_num

private theorem invsquare_eq_rpow {t : ℝ} (ht : 0 < t) :
    (t ^ 2)⁻¹ = t ^ (-2 : ℝ) := by
  rw [show (-2 : ℝ) = -(2 : ℝ) by norm_num, Real.rpow_neg ht.le,Real.rpow_two]

/-- Exact outgoing cubic Green moment, with the factor one-half. -/
theorem cubic_green_kernel_integral (r : ℝ) (hr : 0 < r) :
    IntegrableOn (fun t : ℝ => (t-r)*(t^3)⁻¹) (Ioi r) ∧
    (∫ t in Ioi r, (t-r)*(t^3)⁻¹) = (2*r)⁻¹ := by
  have hi2 := integrableOn_Ioi_rpow_of_lt (by norm_num : (-2:ℝ) < -1) hr
  have hi3 := integrableOn_Ioi_rpow_of_lt (by norm_num : (-3:ℝ) < -1) hr
  have he (t : ℝ) (ht : t ∈ Ioi r) :
      (t-r)*(t^3)⁻¹ = t^(-2:ℝ) - r*t^(-3:ℝ) := by
    have hp : 0 < t := hr.trans ht
    rw [← invcube_eq_rpow hp, ← invsquare_eq_rpow hp]
    field_simp [hp.ne']
  have hi : IntegrableOn (fun t : ℝ => t^(-2:ℝ)-r*t^(-3:ℝ)) (Ioi r) :=
    hi2.sub (hi3.const_mul r)
  refine ⟨hi.congr_fun (fun t ht => (he t ht).symm) measurableSet_Ioi, ?_⟩
  have hI2 : (∫ t : ℝ in Ioi r, t^(-2:ℝ)) = r⁻¹ := by
    rw [integral_Ioi_rpow_of_lt (by norm_num : (-2:ℝ) < -1) hr]
    norm_num
    rw [Real.rpow_neg_one]
  have hI3 : (∫ t : ℝ in Ioi r, t^(-3:ℝ)) = (r^2)⁻¹/2 := by
    rw [integral_Ioi_rpow_of_lt (by norm_num : (-3:ℝ) < -1) hr]
    norm_num
  calc
    _ = ∫ t in Ioi r, t^(-2:ℝ)-r*t^(-3:ℝ) :=
      setIntegral_congr_fun measurableSet_Ioi he
    _ = (∫ t : ℝ in Ioi r, t^(-2:ℝ)) -
        r*(∫ t : ℝ in Ioi r, t^(-3:ℝ)) := by
      rw [integral_sub hi2 (hi3.const_mul r),integral_const_mul]
    _ = _ := by
      rw [hI2,hI3]
      field_simp [hr.ne']; ring

/-- Quantitative transfer of a cubic source coefficient to the actual
Green correction. The hypothesis is a source estimate, not the desired
asymptotic of the solution. -/
theorem green_cubic_tail_error (g : ℝ → ℝ)
    (hg : Integrable g halfLineMeasure)
    (hm : Integrable (fun t => t*g t) halfLineMeasure)
    (r C ε : ℝ) (hr : 0 < r) (_hε : 0 ≤ ε)
    (hbound : ∀ t : ℝ, r < t → |t^3*g t-C| ≤ ε) :
    |r*(halfLineMinGreen g r-(∫ t, t*g t ∂halfLineMeasure))+C/2| ≤ ε/2 := by
  have hdef := green_firstMoment_defect g hg hm r
  rw [tail_measure hr.le] at hdef
  have hiG : IntegrableOn (fun t => (t-r)*g t) (Ioi r) := by
    have hi := hm.sub (halfLineMinGreen_kernel_integrable g hg r)
    have ht : IntegrableOn (fun t => t*g t-min r t*g t) (Ioi r) halfLineMeasure :=
      hi.integrableOn
    unfold IntegrableOn at ht
    rw [tail_measure hr.le] at ht
    have ht' : IntegrableOn (fun t => t*g t-min r t*g t) (Ioi r) := ht
    refine ht'.congr_fun (fun t ht => ?_) measurableSet_Ioi
    change t*g t-min r t*g t = (t-r)*g t
    rw [min_eq_left ht.le]
    ring
  obtain ⟨hiK,hK⟩ := cubic_green_kernel_integral r hr
  have hiC := hiK.const_mul C
  have hI : (∫ t in Ioi r, ((t-r)*g t-C*((t-r)*(t^3)⁻¹))) =
      (∫ t in Ioi r, (t-r)*g t)-C*(2*r)⁻¹ := by
    rw [integral_sub hiG hiC,integral_const_mul,hK]
  have hB : |∫ t in Ioi r, ((t-r)*g t-C*((t-r)*(t^3)⁻¹))| ≤
      ε*(2*r)⁻¹ := by
    calc
      _ ≤ ∫ t in Ioi r, |(t-r)*g t-C*((t-r)*(t^3)⁻¹)| :=
        abs_integral_le_integral_abs
      _ ≤ ∫ t in Ioi r, ε*((t-r)*(t^3)⁻¹) := by
        apply integral_mono_ae (hiG.sub hiC).abs (hiK.const_mul ε)
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        have hp : 0 < t := hr.trans ht
        have he : (t-r)*g t-C*((t-r)*(t^3)⁻¹) =
            ((t-r)*(t^3)⁻¹)*(t^3*g t-C) := by
          field_simp [hp.ne'] <;> ring
        change |(t-r)*g t-C*((t-r)*(t^3)⁻¹)| ≤ ε*((t-r)*(t^3)⁻¹)
        have hk0 : 0 ≤ (t-r)*(t^3)⁻¹ := mul_nonneg (sub_nonneg.mpr ht.le) (inv_nonneg.mpr (pow_nonneg hp.le 3))
        rw [he,abs_mul,abs_of_nonneg hk0]
        simpa only [mul_comm ε] using
          mul_le_mul_of_nonneg_left (hbound t ht) hk0
      _ = _ := by rw [integral_const_mul,hK]
  rw [hI] at hB
  have he : r*(halfLineMinGreen g r-(∫ t, t*g t ∂halfLineMeasure))+C/2 =
      -r*((∫ t in Ioi r, (t-r)*g t)-C*(2*r)⁻¹) := by
    have hd : halfLineMinGreen g r - (∫ t, t*g t ∂halfLineMeasure) =
        -(∫ t in Ioi r, (t-r)*g t) := by linarith only [hdef]
    rw [hd]
    field_simp [hr.ne'] <;> ring
  rw [he,abs_mul,abs_neg,abs_of_pos hr]
  calc
    _ ≤ r*(ε*(2*r)⁻¹) := mul_le_mul_of_nonneg_left hB hr.le
    _ = _ := by field_simp [hr.ne'] <;> ring

#print axioms green_firstMoment_defect
#print axioms cubic_green_kernel_integral
#print axioms green_cubic_tail_error
end HBL.V7.DirichletGreenCubicTail
