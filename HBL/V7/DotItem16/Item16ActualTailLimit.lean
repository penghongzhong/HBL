import HBL.V7.DotItem16.Item16NormBounds
import HBL.V7.DotItem16.Item16LogScaleLimit
import HBL.V7.DotItem16.Threshold14Limits
import Mathlib.MeasureTheory.Integral.DominatedConvergence

noncomputable section
open Set MeasureTheory Filter
open scoped Topology
namespace HBL.V7.Item16Reuse
open HBL.Modulation HBL.Modulation.AffineTail

def scaledSignedRow (ψ : ℝ → ℝ) (r u : ℝ) : ℝ :=
  r * (bubble (r*u)^3 * ψ (r*u) * hartreeRadialLog 1 u)

theorem weightedBubble_atTop :
    Tendsto (fun r : ℝ => r * bubble r) atTop (𝓝 1) := by
  have h := Threshold14Audit.phase_mode_limit
  change Tendsto (fun r : ℝ => r / Real.sqrt (1+r^2)) atTop (𝓝 1) at h
  simpa only [bubble, div_eq_mul_inv] using h

theorem scaledSignedRow_limit (ψ : ℝ → ℝ) (q u : ℝ) (hu : 0 < u)
    (hq : Tendsto (fun r => ψ r / r^2) atTop (𝓝 q)) :
    Tendsto (fun r => scaledSignedRow ψ r u) atTop (𝓝 (q*limitingLogDensity u)) := by
  have hMul : Tendsto (fun r : ℝ => r*u) atTop atTop := tendsto_id.atTop_mul_const hu
  have hB := (weightedBubble_atTop.comp hMul).pow 3
  have hP := hq.comp hMul
  have ht := ((hB.mul hP).div_const u).mul_const (hartreeRadialLog 1 u)
  have hT : Tendsto (fun r : ℝ =>
        ((((r*u)*bubble (r*u))^3 * (ψ (r*u)/(r*u)^2))/u) * hartreeRadialLog 1 u)
      atTop (𝓝 (q*limitingLogDensity u)) := by
    simpa only [Function.comp_apply, one_pow, one_mul, limitingLogDensity,
      div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using ht
  apply hT.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with r hr
  have hru := mul_pos hr hu
  unfold scaledSignedRow
  field_simp

theorem scaledSignedRow_bound (ψ : ℝ → ℝ) (M r u : ℝ)
    (hM : 0 ≤ M) (hr : 0 < r) (hu : 0 < u)
    (hψ : ∀ t > 0, |ψ t| ≤ M*t*Real.sqrt (1+t^2)) :
    ‖scaledSignedRow ψ r u‖ ≤ M * limitingLogDensity u := by
  have h := weightedP2_row_bound ψ M r (r*u) hr (mul_pos hr hu) (hψ _ (mul_pos hr hu))
  rw [radialLog_on_dilate r r u hr, div_self hr.ne'] at h
  unfold scaledSignedRow
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos hr]
  calc
    _ ≤ r * (M * positiveMajorantDensity r (r*u)) := mul_le_mul_of_nonneg_left h hr.le
    _ = M * scaledPositiveDensity r u := by rw [scaledPositiveDensity_identity r u hr]; ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ hM
      unfold scaledPositiveDensity limitingLogDensity
      have hcoeff : r^2*u/(1+(r*u)^2) ≤ 1/u := by
        apply (le_div_iff₀ hu).2
        rw [div_mul_eq_mul_div]
        apply (div_le_iff₀ (by positivity : 0 < 1+(r*u)^2)).2
        nlinarith
      calc
        _ ≤ (1/u) * hartreeRadialLog 1 u := mul_le_mul_of_nonneg_right hcoeff
          (hartreeRadialLog_nonneg 1 u zero_lt_one hu)
        _ = _ := by ring

theorem scaledSignedRow_integral_limit (ψ : ℝ → ℝ) (hψm : AEMeasurable ψ (volume.restrict (Ioi (0:ℝ))))
    (M q : ℝ) (hM : 0 ≤ M) (hψ : ∀ t > 0, |ψ t| ≤ M*t*Real.sqrt (1+t^2))
    (hq : Tendsto (fun r => ψ r / r^2) atTop (𝓝 q)) :
    Tendsto (fun r : ℝ => ∫ u in Ioi (0:ℝ), scaledSignedRow ψ r u)
      atTop (𝓝 (q*(Real.pi^2/2))) := by
  obtain ⟨hi,hE⟩ := limitingLogDensity_exact
  let μ := volume.restrict (Ioi (0:ℝ))
  have hGlobal : AEMeasurable ((Ioi (0:ℝ)).indicator ψ) (volume : Measure ℝ) :=
    (aemeasurable_indicator_iff measurableSet_Ioi).2 hψm
  have m : ∀ᶠ r in (atTop : Filter ℝ), AEStronglyMeasurable (scaledSignedRow ψ r) μ := by
    filter_upwards [eventually_gt_atTop (0:ℝ)] with r hr
    have hScale : Measure.QuasiMeasurePreserving (fun u : ℝ => r*u) volume volume :=
      Measure.quasiMeasurePreserving_smul volume hr.ne'
    have hc := (hGlobal.comp_quasiMeasurePreserving hScale).restrict (s := Ioi (0:ℝ))
    have hψr : AEMeasurable (fun u : ℝ => ψ (r*u)) μ := by
      apply hc.congr
      filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with u hu
      exact indicator_of_mem (mul_pos hr hu) _
    have hB : Measurable (fun u : ℝ => bubble (r*u)^3) := by unfold bubble; fun_prop
    have hL : Measurable (hartreeRadialLog 1) := by unfold hartreeRadialLog; fun_prop
    exact (((hB.aemeasurable.mul hψr).mul hL.aemeasurable).const_mul r).aestronglyMeasurable
  have hlim : ∀ᵐ u ∂μ, Tendsto (fun r => scaledSignedRow ψ r u) atTop
      (𝓝 (q*limitingLogDensity u)) := by
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with u hu
    exact scaledSignedRow_limit ψ q u hu hq
  have hb : ∀ᶠ r in atTop, ∀ᵐ u ∂μ, ‖scaledSignedRow ψ r u‖ ≤ M*limitingLogDensity u := by
    filter_upwards [eventually_gt_atTop (0:ℝ)] with r hr
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with u hu
    exact scaledSignedRow_bound ψ M r u hM hr hu hψ
  have ht := tendsto_integral_filter_of_dominated_convergence
     (fun u => M*limitingLogDensity u) m
     hb (hi.const_mul M) hlim
  rw [integral_const_mul,hE] at ht
  exact ht

/-- Exact limit for the manuscript's actual operator, without external Riesz convolution. -/
theorem original16_actual_operator_limit (ψ : ℝ → ℝ) (hψm : AEMeasurable ψ (volume.restrict (Ioi (0:ℝ))))
    (M q : ℝ) (hM : 0 ≤ M) (hψ : ∀ t > 0, |ψ t| ≤ M*t*Real.sqrt (1+t^2))
    (hq : Tendsto (fun r => ψ r / r^2) atTop (𝓝 q)) :
    Tendsto (fun r : ℝ => r^3 * nonlocalApply ψ r) atTop
      (𝓝 (4*hartreeKappa*q*Real.pi^3)) := by
  have hT := (weightedBubble_atTop.pow 3).mul (scaledSignedRow_integral_limit ψ hψm M q hM hψ hq)
  have hT' := hT.const_mul (8*Real.pi*hartreeKappa)
  have ht : 8*Real.pi*hartreeKappa * (1^3 * (q*(Real.pi^2/2))) = 4*hartreeKappa*q*Real.pi^3 := by ring
  rw [ht] at hT'
  apply hT'.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with r hr
  let F := fun u => bubble u^3 * ψ u * hartreeRadialLog r u
  have hEq : (∫ u in Ioi (0:ℝ), scaledSignedRow ψ r u) = ∫ u in Ioi (0:ℝ), F u := by
    have hForm (u : ℝ) : scaledSignedRow ψ r u = r * F (r*u) := by
      unfold scaledSignedRow F
      rw [radialLog_on_dilate r r u hr, div_self hr.ne']
    simp_rw [hForm]
    rw [integral_const_mul, ← smul_eq_mul, integral_comp_mul_left_Ioi' F 0 hr, mul_zero]
  rw [hEq, original16_operator_exact_row]
  change 8 * Real.pi * hartreeKappa * ((r * bubble r)^3 * (∫ u in Ioi (0:ℝ), F u)) =
    r^3 * ((8 * Real.pi * hartreeKappa * bubble r^3) * (∫ u in Ioi (0:ℝ), F u))
  ring

#print axioms original16_actual_operator_limit
end HBL.V7.Item16Reuse
