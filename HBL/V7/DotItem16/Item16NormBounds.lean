import HBL.V7.DotItem16.Item16PositiveMajorant
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

noncomputable section
open Set MeasureTheory Filter
namespace HBL.V7.Item16Reuse
open HBL.Modulation HBL.Modulation.AffineTail HBL.Modulation.Monopole

/-- The exact integrand bound directly from the frozen P₂ growth envelope. -/
theorem weightedP2_row_bound (ψ : ℝ → ℝ) (M r ρ : ℝ)
    (hr : 0 < r) (hρ : 0 < ρ) (hψ : |ψ ρ| ≤ M*ρ*Real.sqrt (1+ρ^2)) :
    |bubble ρ ^ 3 * ψ ρ * hartreeRadialLog r ρ| ≤ M * positiveMajorantDensity r ρ := by
  have hlog := hartreeRadialLog_nonneg r ρ hr hρ
  have hs : 0 < Real.sqrt (1+ρ^2) := Real.sqrt_pos.2 (by positivity)
  have hw : 0 ≤ bubble ρ := by unfold bubble; positivity
  have hsq := Real.sq_sqrt (show 0 ≤ 1+ρ^2 by positivity)
  rw [abs_mul, abs_mul, abs_of_nonneg (pow_nonneg hw _), abs_of_nonneg hlog]
  calc
    _ ≤ (bubble ρ ^3 * (M*ρ*Real.sqrt (1+ρ^2))) * hartreeRadialLog r ρ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hψ (pow_nonneg hw _)) hlog
    _ = _ := by
      unfold bubble positiveMajorantDensity
      generalize Real.sqrt (1+ρ^2) = s at hs hsq ⊢
      rw [← hsq]
      field_simp

/-- Frozen #16's quantitative bound is paid by the finite exact logarithmic
majorant and proves absolute integrability of the actual signed row as well. -/
theorem original16_signed_row_bound (ψ : ℝ → ℝ) (hψm : AEMeasurable ψ (volume.restrict (Ioi (0:ℝ))))
    (M r : ℝ) (_hM : 0 ≤ M) (hr : 0 < r)
    (hgrowth : ∀ ρ > 0, |ψ ρ| ≤ M*ρ*Real.sqrt (1+ρ^2)) :
    IntegrableOn (fun ρ => bubble ρ^3 * ψ ρ * hartreeRadialLog r ρ) (Ioi 0) ∧
      |∫ ρ in Ioi (0:ℝ), bubble ρ^3 * ψ ρ * hartreeRadialLog r ρ| ≤
        M * (Real.pi * Real.arctan r) := by
  have hBubble : Measurable (fun ρ => bubble ρ^3) := by unfold bubble; fun_prop
  have hLog : Measurable (hartreeRadialLog r) := by unfold hartreeRadialLog; fun_prop
  have hMrow := (hBubble.aemeasurable.mul hψm).mul hLog.aemeasurable
  obtain ⟨hI,hval⟩ := positiveMajorant_exact_integrable r hr
  have hm : IntegrableOn (fun ρ => M * positiveMajorantDensity r ρ) (Ioi 0) := hI.const_mul M
  have hpoint : ∀ᵐ ρ ∂volume.restrict (Ioi (0:ℝ)),
      |bubble ρ^3 * ψ ρ * hartreeRadialLog r ρ| ≤ M * positiveMajorantDensity r ρ := by
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with ρ hρ
    exact weightedP2_row_bound ψ M r ρ hr hρ (hgrowth ρ hρ)
  have hL : IntegrableOn (fun ρ => bubble ρ^3 * ψ ρ * hartreeRadialLog r ρ) (Ioi 0) :=
    hm.mono' hMrow.aestronglyMeasurable (hpoint.mono fun _ h => by simpa only [Real.norm_eq_abs] using h)
  refine ⟨hL,?_⟩
  calc
    _ ≤ ∫ ρ in Ioi (0:ℝ), |bubble ρ^3 * ψ ρ * hartreeRadialLog r ρ| :=
      abs_integral_le_integral_abs
    _ ≤ ∫ ρ in Ioi (0:ℝ), M * positiveMajorantDensity r ρ := integral_mono_ae hL.abs hm hpoint
    _ = _ := by rw [integral_const_mul,hval]

theorem original16_operator_exact_row (ψ : ℝ → ℝ) (r : ℝ) :
    nonlocalApply ψ r = (8*Real.pi*hartreeKappa*bubble r^3) *
      (∫ ρ in Ioi (0:ℝ), bubble ρ^3 * ψ ρ * hartreeRadialLog r ρ) := by
  unfold nonlocalApply
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with ρ
  unfold hartreeKernel hartreeRadialLog
  ring

def original16BoundConstant : ℝ := 8*Real.pi^2*hartreeKappa*(1+Real.pi/2)

theorem original16_actual_operator_bounds (ψ : ℝ → ℝ) (hψm : AEMeasurable ψ (volume.restrict (Ioi (0:ℝ))))
    (M r : ℝ) (hM : 0 ≤ M) (hr : 0 < r)
    (hgrowth : ∀ ρ > 0, |ψ ρ| ≤ M*ρ*Real.sqrt (1+ρ^2)) :
    (r ≤ 1 → |nonlocalApply ψ r| ≤ original16BoundConstant*M*r) ∧
    (1 ≤ r → |nonlocalApply ψ r| ≤ original16BoundConstant*M*(r⁻¹)^3) := by
  have hPi := Real.pi_pos
  have hκ : 0 ≤ hartreeKappa := by unfold hartreeKappa; positivity
  have hB : 0 ≤ bubble r := by unfold bubble; positivity
  have h0 : 0 ≤ Real.arctan r := Real.arctan_nonneg.mpr hr.le
  have hF : 0 ≤ 8*Real.pi^2*hartreeKappa*M := by positivity
  have hrow := (original16_signed_row_bound ψ hψm M r hM hr hgrowth).2
  have hbd : |nonlocalApply ψ r| ≤ (8*Real.pi^2*hartreeKappa*M) *
      (bubble r^3*Real.arctan r) := by
    rw [original16_operator_exact_row ψ r, abs_mul, abs_of_nonneg (by positivity :
      0 ≤ 8*Real.pi*hartreeKappa*bubble r^3)]
    exact (mul_le_mul_of_nonneg_left hrow (by positivity)).trans_eq (by ring)
  have hb1 : bubble r ≤ 1 := by
    unfold bubble
    apply inv_le_one_of_one_le₀
    calc
      1 = Real.sqrt (1:ℝ) := by simp
      _ ≤ _ := Real.sqrt_le_sqrt (by nlinarith [sq_nonneg r])
  have hbr : bubble r ≤ r⁻¹ := by
    unfold bubble
    have hh : r ≤ Real.sqrt (1+r^2) := by
      calc
        r = Real.sqrt (r^2) := (Real.sqrt_sq hr.le).symm
        _ ≤ _ := Real.sqrt_le_sqrt (by linarith)
    exact (inv_le_inv₀ (hr.trans_le hh) hr).2 hh
  constructor
  · intro _
    refine hbd.trans ?_
    calc
      _ ≤ (8*Real.pi^2*hartreeKappa*M) * (1*r) :=
        mul_le_mul_of_nonneg_left (mul_le_mul (pow_le_one₀ hB hb1) (Real.arctan_le_self hr.le) h0 zero_le_one) hF
      _ ≤ _ := by
        unfold original16BoundConstant
        have hh : 1 ≤ 1+Real.pi/2 := by linarith
        calc
          _ ≤ (8*Real.pi^2*hartreeKappa*M) * ((1+Real.pi/2)*r) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hh hr.le) hF
          _ = _ := by ring
  · intro _
    refine hbd.trans ?_
    calc
      _ ≤ (8*Real.pi^2*hartreeKappa*M) * ((r⁻¹)^3*(1+Real.pi/2)) := by
        apply mul_le_mul_of_nonneg_left _ hF
        have hh : Real.arctan r ≤ 1+Real.pi/2 := (Real.arctan_lt_pi_div_two r).le.trans (by linarith)
        exact mul_le_mul (pow_le_pow_left₀ hB hbr 3) hh h0 (by positivity)
      _ = _ := by unfold original16BoundConstant; ring

#print axioms original16_actual_operator_bounds
#print axioms original16_signed_row_bound
end HBL.V7.Item16Reuse
