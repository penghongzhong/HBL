import HBL.V7.GeneralAffineWeightedSource
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Analysis.Calculus.Deriv.Support

noncomputable section
open MeasureTheory Set Filter
open scoped ContDiff Topology
namespace HBL.V7.DirichletWeakSecondDerivative
open HBL.Modulation.AffineTail

/-- Twice integrating by parts on a positive interval: the second
derivative is only almost everywhere defined, as for the actual Green
representative. No C² hypothesis on h is imposed. -/
theorem interval_weak_second_derivative (h g φ : ℝ → ℝ)
    (a b : ℝ) (ha : 0 < a) (hab : a ≤ b)
    (hd : DifferentiableOn ℝ h (Ioi 0))
    (hac : AbsolutelyContinuousOnInterval (deriv h) a b)
    (hode : ∀ᵐ r ∂halfLineMeasure, deriv (deriv h) r = -g r)
    (hφ : ContDiff ℝ ∞ φ) (hφa : φ a = 0) (hφb : φ b = 0)
    (hφda : deriv φ a = 0) (hφdb : deriv φ b = 0) :
    -(∫ r in a..b, h r * deriv (deriv φ) r) = ∫ r in a..b, g r * φ r := by
  have hφ1 := (contDiff_infty_iff_deriv.mp hφ).2
  have hφ2 := (contDiff_infty_iff_deriv.mp hφ1).2
  have hφac : AbsolutelyContinuousOnInterval φ a b :=
    (hφ.contDiffOn.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ ∞)).absolutelyContinuousOnInterval
  have hpos : uIcc a b ⊆ Ioi (0:ℝ) := by
    rw [uIcc_of_le hab]
    intro x hx
    exact ha.trans_le hx.1
  have hd' (r : ℝ) (hr : r ∈ uIcc a b) : HasDerivAt h (deriv h r) r :=
    ((hd r (hpos hr)).differentiableAt (isOpen_Ioi.mem_nhds (hpos hr))).hasDerivAt
  have hi := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (a := a) (b := b) (u := h) (u' := deriv h)
    (v := deriv φ) (v' := deriv (deriv φ))
    hd' (fun r _ => ((contDiff_infty_iff_deriv.mp hφ1).1 r).hasDerivAt)
    hac.continuousOn.intervalIntegrable (hφ2.continuous.intervalIntegrable a b)
  have hj := hac.integral_mul_deriv_eq_deriv_mul hφac
  rw [hφda,hφdb,mul_zero,mul_zero,sub_self,zero_sub] at hi
  rw [hφa,hφb,mul_zero,mul_zero,sub_self,zero_sub] at hj
  have hode' : ∀ᵐ r ∂(volume : Measure ℝ), r ∈ Ioi (0:ℝ) →
      deriv (deriv h) r = -g r := (ae_restrict_iff' measurableSet_Ioi).mp hode
  have hk : (∫ r in a..b, deriv (deriv h) r * φ r) =
      -(∫ r in a..b, g r * φ r) := by
    rw [← intervalIntegral.integral_neg]
    apply intervalIntegral.integral_congr_ae
    filter_upwards [hode'] with r hr hmem
    rw [uIoc_of_le hab] at hmem
    rw [hr (ha.trans hmem.1),neg_mul]
  linarith

private theorem integral_cap (F : ℝ → ℝ) (a b : ℝ)
    (ha : 0 < a) (hab : a ≤ b)
    (hF : ∀ r, r ∉ Ioo a b → F r = 0) :
    (∫ r, F r ∂halfLineMeasure) = ∫ r in a..b, F r := by
  change (∫ r in Ioi (0:ℝ), F r) = _
  rw [intervalIntegral.integral_of_le hab]
  apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
    (show Ioc a b ⊆ Ioi (0:ℝ) from fun r hr => ha.trans hr.1)
  intro r hr
  exact hF r (fun hh => hr.2 ⟨hh.1,hh.2.le⟩)

/-- Exact distributional testing on the half-line for any smooth test
whose support lies in a strictly positive finite interval. -/
theorem halfLine_weak_second_derivative_on_support (h g φ : ℝ → ℝ)
    (a b : ℝ) (ha : 0 < a) (hab : a ≤ b)
    (hd : DifferentiableOn ℝ h (Ioi 0))
    (hac : AbsolutelyContinuousOnInterval (deriv h) a b)
    (hode : ∀ᵐ r ∂halfLineMeasure, deriv (deriv h) r = -g r)
    (hφ : ContDiff ℝ ∞ φ) (hSupp : tsupport φ ⊆ Ioo a b) :
    -(∫ r, h r * deriv (deriv φ) r ∂halfLineMeasure) =
      ∫ r, g r * φ r ∂halfLineMeasure := by
  have hφzero (r : ℝ) (hr : r ∉ Ioo a b) : φ r = 0 :=
    image_eq_zero_of_notMem_tsupport (fun hh => hr (hSupp hh))
  have hφdzero (r : ℝ) (hr : r ∉ Ioo a b) : deriv φ r = 0 :=
    deriv_of_notMem_tsupport (fun hh => hr (hSupp hh))
  have hφddzero (r : ℝ) (hr : r ∉ Ioo a b) : deriv (deriv φ) r = 0 :=
    deriv_of_notMem_tsupport (fun hh => hr (hSupp (tsupport_deriv_subset hh)))
  rw [integral_cap _ a b ha hab (fun r hr => by rw [hφddzero r hr,mul_zero]),
      integral_cap _ a b ha hab (fun r hr => by rw [hφzero r hr,mul_zero])]
  exact interval_weak_second_derivative h g φ a b ha hab hd hac hode hφ
    (hφzero a (by simp)) (hφzero b (by simp))
    (hφdzero a (by simp)) (hφdzero b (by simp))

#print axioms interval_weak_second_derivative
#print axioms halfLine_weak_second_derivative_on_support
end HBL.V7.DirichletWeakSecondDerivative
