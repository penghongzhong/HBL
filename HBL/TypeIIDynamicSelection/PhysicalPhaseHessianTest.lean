import HBL.TypeIIDynamicSelection.ActualHartreeComplexTaylorBubbleBound
import HBL.ThresholdTestExistence
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic

noncomputable section
open Set MeasureTheory Filter
open scoped Topology
namespace HBL.TypeIIDynamicSelection.PhaseHessianTest
open HBL.Modulation HBL.Modulation.Monopole HBL.Modulation.AffineTail

/-- A fixed radial smooth test supported away from the observation radius one. -/
def probe (r : ℝ) : ℂ := ((bubble r * thresholdBump r : ℝ) : ℂ)

def response (U : ℝ → ℂ) : ℂ := actualHartreeComplexLinearization U probe 1

private theorem response_at_one (U : ℝ → ℂ) :
    response U =
      (radialHartreePotential (fun x => actualHartreeComplexDensityLinear (U x) (probe x)) 1 *
        ‖U 1‖^2 : ℝ) * (U 1) := by
  have hz : probe 1 = 0 := by simp [probe, thresholdBump_zero_of_one_le 1 le_rfl]
  simp [response, actualHartreeComplexLinearization, hz, actualHartreeComplexCubicLinear,
    actualHartreeComplexRealPair, actualHartreeComplexCubic, mul_assoc]

private def density (x : ℝ) : ℝ := 4 * bubble x ^ 4 * thresholdBump x

private theorem density_at_bubble (x : ℝ) :
    actualHartreeComplexDensityLinear (bubble x : ℂ) (probe x) = density x := by
  simp only [actualHartreeComplexDensityLinear, actualHartreeComplexRealPair, probe,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, Complex.norm_real,
    Real.norm_eq_abs, sq_abs, density]
  ring

/-- Positivity is proved for the actual inverse-square radial kernel and test. -/
theorem bubble_test_response_pos : 0 < (response (fun x => (bubble x : ℂ))).re := by
  have hb (x : ℝ) : 0 < bubble x := by unfold bubble; positivity
  have hm : Measurable density :=
    ((measurable_const.mul (bubble_contDiff_infty.continuous.measurable.pow_const 4)).mul
      thresholdBump.continuous.measurable)
  have hbound (x : ℝ) (_hx : 0 < x) : |density x| ≤ 4 * bubble x ^ 4 := by
    have hn : 0 ≤ density x := mul_nonneg (by positivity) thresholdBump.nonneg
    rw [abs_of_nonneg hn]
    exact mul_le_of_le_one_right (by positivity) thresholdBump.le_one
  let row := fun x : ℝ => x * hartreeRadialLog 1 x * density x
  have hi : IntegrableOn row (Ioi 0) :=
    (actual_Hartree_bubble_four_potential_domination density hm (by norm_num : (0:ℝ) ≤ 4)
      hbound (by norm_num : (0:ℝ) < 1)).1
  have hn : 0 ≤ᵐ[volume.restrict (Ioi (0:ℝ))] row := by
    filter_upwards [ae_restrict_mem (μ := volume) (s := Ioi (0:ℝ)) measurableSet_Ioi] with x hx
    exact mul_nonneg (mul_nonneg (le_of_lt hx) (hartreeRadialLog_nonneg 1 x one_pos hx))
      (mul_nonneg (by positivity) thresholdBump.nonneg)
  have hs : Ioo (3/8:ℝ) (5/8) ⊆ Function.support row ∩ Ioi (0:ℝ) := by
    intro x hx
    have hx0 : 0 < x := by linarith [hx.1]
    have hx1 : x < 1 := by linarith [hx.2]
    have hone : thresholdBump x = 1 := by
      apply thresholdBump.one_of_mem_closedBall
      change dist x (1/2:ℝ) ≤ 1/8
      rw [Real.dist_eq, abs_le]
      constructor <;> linarith [hx.1,hx.2]
    have hlog : 0 < hartreeRadialLog 1 x := by
      unfold hartreeRadialLog
      rw [abs_of_pos (sub_pos.mpr hx1)]
      exact Real.log_pos ((lt_div_iff₀ (sub_pos.mpr hx1)).mpr (by linarith))
    refine ⟨?_, hx0⟩
    change x * hartreeRadialLog 1 x * (4 * bubble x^4 * thresholdBump x) ≠ 0
    rw [hone]
    exact (mul_pos (mul_pos hx0 hlog) (mul_pos (mul_pos (by norm_num) (pow_pos (hb x) 4)) one_pos)).ne'
  have hspos : 0 < volume (Ioo (3/8:ℝ) (5/8)) :=
    isOpen_Ioo.measure_pos _ ⟨1/2,by norm_num⟩
  have hint : 0 < ∫ x in Ioi (0:ℝ), row x :=
    (setIntegral_pos_iff_support_of_nonneg_ae hn hi).mpr (hspos.trans_le (measure_mono hs))
  have hP : 0 < radialHartreePotential density 1 := by
    unfold radialHartreePotential
    exact mul_pos (by unfold hartreeKappa; positivity) hint
  rw [response_at_one]
  simp only [density_at_bubble, ← Complex.ofReal_mul, Complex.ofReal_re, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos (hb 1)]
  exact mul_pos (mul_pos hP (sq_pos_of_pos (hb 1))) (hb 1)

/-- The modulus of the true Hessian difference controls the phase at radius one.
Only the value at that radius is used; all distant background values are free. -/
theorem phase_detected_by_hessian (U : ℝ → ℂ) :
    |(U 1).im| * (response (fun x => (bubble x : ℂ))).re ≤
      ‖U 1‖ * ‖response U - response (fun x => (bubble x : ℂ))‖ := by
  let base := response (fun x => (bubble x : ℂ))
  have hreal : base.im = 0 := by
    dsimp [base]
    rw [response_at_one, ← Complex.ofReal_mul]
    exact Complex.ofReal_im _
  have hpar : (U 1).re * (response U).im - (U 1).im * (response U).re = 0 := by
    rw [response_at_one]
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
      Complex.mul_re, sub_zero]
    ring
  have hid : ((starRingEnd ℂ (U 1)) * (response U - base)).im = (U 1).im * base.re := by
    rw [Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.sub_im, Complex.sub_re, hreal]
    linarith only [hpar]
  have h := Complex.abs_im_le_norm ((starRingEnd ℂ (U 1)) * (response U - base))
  rw [hid, abs_mul, abs_of_pos bubble_test_response_pos, norm_mul, Complex.norm_conj] at h
  exact h

/-- This is the manuscript's normalized B₁(1); the two arctangent terms cancel. -/
def firstPhaseAtOne : ℝ := bubble 1 * (Real.log 2 - 3/4)

/-- Evaluation of the displayed positive-radius first phase corrector.
At radius one the two arctangent terms cancel exactly. -/
theorem manuscript_first_phase_value :
    bubble 1 * ((1:ℝ)^2/4 - 1 * Real.arctan 1 + Real.log (1 + (1:ℝ)^2) +
      Real.arctan 1 / 1 - 1) = firstPhaseAtOne := by
  rw [show (1:ℝ) + 1^2 = 2 by norm_num]
  unfold firstPhaseAtOne
  ring

theorem first_phase_at_one_neg : firstPhaseAtOne < 0 := by
  have hb : 0 < bubble 1 := by unfold bubble; positivity
  exact mul_neg_of_pos_of_neg hb (by linarith [Real.log_two_lt_d9])

/-- Direct lower bound on the admissible frozen path b=2/(3s) at the
normalized first inner core. The rest of the spatial background is free. -/
theorem normalized_core_detected_at_inverse_time (U : ℝ → ℂ) (s : ℝ) (hs : 1 ≤ s)
    (hU : U 1 = (bubble 1 : ℂ) +
      (((2/3:ℝ)/s * firstPhaseAtOne : ℝ) : ℂ) * Complex.I) :
    (2/3:ℝ) * |firstPhaseAtOne| * (response (fun x => (bubble x : ℂ))).re ≤
      (bubble 1 + (2/3:ℝ) * |firstPhaseAtOne|) *
        (s * ‖response U - response (fun x => (bubble x : ℂ))‖) := by
  let b : ℝ := (2/3:ℝ)/s
  have hs0 : 0 < s := by linarith
  have hb : 0 ≤ b := by dsimp [b]; positivity
  have hbu : b ≤ 2/3 := by
    dsimp [b]
    apply (div_le_iff₀ hs0).mpr
    linarith
  have hc : s * b = 2/3 := by dsimp [b]; field_simp
  have hW : 0 < bubble 1 := by unfold bubble; positivity
  have hi : (U 1).im = b * firstPhaseAtOne := by
    rw [hU]
    simp [b]
  have hu : ‖U 1‖ ≤ bubble 1 + (2/3:ℝ) * |firstPhaseAtOne| := by
    rw [hU]
    apply (norm_add_le _ _).trans
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hW, abs_mul, abs_of_nonneg hb]
    linarith [mul_le_mul_of_nonneg_right hbu (abs_nonneg firstPhaseAtOne)]
  let w := response (fun x => (bubble x : ℂ))
  have htest := phase_detected_by_hessian U
  rw [hi, abs_mul, abs_of_nonneg hb] at htest
  calc
    _ = s * (b * |firstPhaseAtOne| * w.re) := by
      rw [← hc]
      ring
    _ ≤ s * (‖U 1‖ * ‖response U - w‖) :=
      mul_le_mul_of_nonneg_left htest hs0.le
    _ ≤ s * ((bubble 1 + (2/3:ℝ) * |firstPhaseAtOne|) * ‖response U - w‖) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hu (norm_nonneg _)) hs0.le
    _ = _ := by ring

/-- A family retaining the leading imaginary inner jet cannot have an o(1/s)
Hessian difference, even if every correction is arbitrary off the observation
point. The conclusion also permits an o(1/s) error in the phase jet. -/
theorem first_phase_excludes_integrable_hessian
    (U : ℝ → ℝ → ℂ) (β : ℝ) (hβ : 0 < β)
    (hval : Tendsto (fun s => U s 1) atTop (𝓝 (bubble 1 : ℂ)))
    (hphase : Tendsto (fun s => s * (U s 1).im) atTop (𝓝 (β * firstPhaseAtOne))) :
    ¬ Tendsto (fun s => s * ‖response (U s) - response (fun x => (bubble x : ℂ))‖)
      atTop (𝓝 0) := by
  intro hfast
  let w := response (fun x => (bubble x : ℂ))
  have hle : ∀ᶠ s : ℝ in atTop, |s * (U s 1).im| * w.re ≤
      ‖U s 1‖ * (s * ‖response (U s) - w‖) := by
    filter_upwards [eventually_ge_atTop (0:ℝ)] with s hs
    rw [abs_mul, abs_of_nonneg hs]
    calc
      _ = s * (|(U s 1).im| * w.re) := by ring
      _ ≤ _ := (mul_le_mul_of_nonneg_left (phase_detected_by_hessian (U s)) hs).trans_eq (by ring)
  have hz := le_of_tendsto_of_tendsto (hphase.abs.mul_const w.re) (hval.norm.mul hfast) hle
  have hp : 0 < |β * firstPhaseAtOne| * w.re :=
    mul_pos (abs_pos.mpr (mul_ne_zero hβ.ne' first_phase_at_one_neg.ne)) bubble_test_response_pos
  linarith

#print axioms bubble_test_response_pos
#print axioms phase_detected_by_hessian
#print axioms manuscript_first_phase_value
#print axioms first_phase_at_one_neg
#print axioms normalized_core_detected_at_inverse_time
#print axioms first_phase_excludes_integrable_hessian
end HBL.TypeIIDynamicSelection.PhaseHessianTest
