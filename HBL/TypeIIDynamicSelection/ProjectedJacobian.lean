import HBL.TypeIIDynamicSelection.SelectedModulationProjection
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! The tested scale column is a zeroth-order compact moment of the field.
This removes the radial derivative of the field from the tested Jacobian. -/

noncomputable section
open Set MeasureTheory Filter
open scoped Topology
namespace HBL.TypeIIDynamicSelection
open HBL.Modulation HBL.Modulation.Monopole

/-- The coefficient left on the compact test after moving the radial scaling
generator off the physical field. -/
def adjointDilationTest (ζ : ℝ → ℝ) (r : ℝ) : ℝ :=
  -(3 / 2 * ζ r + r * deriv ζ r)

theorem compact_moment_dilation_adjoint (R : ℝ) (hR : 0 ≤ R) (ζ f : ℝ → ℝ)
    (hζ : ContDiff ℝ 1 ζ) (hf : ContDiff ℝ 1 f) (hzR : ζ R = 0) :
    compactThresholdPairing R ζ (dilationGenerator f) =
      compactThresholdPairing R (adjointDilationTest ζ) f := by
  let G := fun r : ℝ => r^2 * ζ r * f r
  let A := fun r : ℝ => ζ r * (r * dilationGenerator f r)
  let B := fun r : ℝ => adjointDilationTest ζ r * (r * f r)
  have hg (r : ℝ) : HasDerivAt G (A r - B r) r := by
    have hpoly := ((hasDerivAt_id r).pow 2).mul ((hζ.differentiable (by norm_num)) r).hasDerivAt
    have hh := hpoly.mul ((hf.differentiable (by norm_num)) r).hasDerivAt
    apply hh.congr_deriv
    change (2 * r ^ (2 - 1 : ℕ) * 1 * ζ r + r^2 * deriv ζ r) * f r +
      r^2 * ζ r * deriv f r = ζ r * (r * (f r / 2 + r * deriv f r)) -
      (-(3 / 2 * ζ r + r * deriv ζ r)) * (r * f r)
    ring
  have hz' : Continuous (deriv ζ) := (contDiff_one_iff_deriv.mp hζ).2
  have hf' : Continuous (deriv f) := (contDiff_one_iff_deriv.mp hf).2
  have hζc := hζ.continuous
  have hfc := hf.continuous
  have hA : Continuous A := by
    dsimp [A, dilationGenerator]
    fun_prop
  have hB : Continuous B := by
    dsimp [B, adjointDilationTest]
    fun_prop
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := (0 : ℝ)) (b := R) (fun r _ => hg r) ((hA.sub hB).intervalIntegrable _ _)
  have hzero : G R - G 0 = 0 := by simp [G, hzR]
  rw [hzero, intervalIntegral.integral_sub (hA.intervalIntegrable _ _) (hB.intervalIntegrable _ _)] at he
  unfold compactThresholdPairing radialU
  simpa only [intervalIntegral.integral_of_le hR, A, B] using sub_eq_zero.mp he

/-- Both entries of the actual complex scale column can be tested without
taking a spatial derivative of either component of the input field. -/
theorem scale_column_as_zeroth_moments (v : ℝ → ℂ) (hv : ContDiff ℝ 1 v) :
    scaleColumn v =
      (compactThresholdPairing (Real.exp 1) (adjointDilationTest normalizedZetaPlus)
          (fun r => (v r).re),
       compactThresholdPairing (Real.exp 1) (adjointDilationTest normalizedZetaMinus)
          (fun r => (v r).im)) := by
  have hRe : ContDiff ℝ 1 (fun r => (v r).re) := Complex.reCLM.contDiff.comp hv
  have hIm : ContDiff ℝ 1 (fun r => (v r).im) := Complex.imCLM.contDiff.comp hv
  have hve := hv.differentiable (by norm_num)
  have hre (r : ℝ) : (complexRadialDilation v r).re =
      dilationGenerator (fun x => (v x).re) r := by
    have hd : deriv (fun x => (v x).re) r = (deriv v r).re :=
      (Complex.reCLM.hasFDerivAt.comp_hasDerivAt r (hve r).hasDerivAt).deriv
    simp [complexRadialDilation, dilationGenerator, hd, Complex.mul_re]
  have him (r : ℝ) : (complexRadialDilation v r).im =
      dilationGenerator (fun x => (v x).im) r := by
    have hd : deriv (fun x => (v x).im) r = (deriv v r).im :=
      (Complex.imCLM.hasFDerivAt.comp_hasDerivAt r (hve r).hasDerivAt).deriv
    simp [complexRadialDilation, dilationGenerator, hd, Complex.mul_im]
  have h1 : 1 ≤ Real.exp 1 := (Real.one_le_exp (by norm_num))
  apply Prod.ext
  · change compactThresholdPairing _ _ _ = _
    simp only [hre]
    exact compact_moment_dilation_adjoint _ (Real.exp_pos 1).le _ _
      (normalizedZetaPlus_contDiff_infty.of_le (by simp)) hRe
      (normalizedZetaPlus_zero_of_one_le _ h1)
  · change compactThresholdPairing _ _ _ = _
    simp only [him]
    exact compact_moment_dilation_adjoint _ (Real.exp_pos 1).le _ _
      (normalizedZetaMinus_contDiff_infty.of_le (by simp)) hIm
      (normalizedZetaMinus_zero_of_one_le _ h1)

/-- The original normalized thresholds give an exact nondegenerate scale and
phase matrix at W, with the sign convention omega = -gamma_s. -/
theorem selected_jacobian_at_hartree_bubble :
    selectedJacobian (fun r => (bubble r : ℂ)) = -1 := by
  have hp : compactThresholdPairing (Real.exp 1) normalizedZetaPlus (dilationGenerator bubble) = 1 := by
    simpa only [intervalIntegral.integral_of_le (Real.exp_pos 1).le,
      radialResonancePlus, compactThresholdPairing, radialU] using normalizedZetaPlus_normalized
  have hm : compactThresholdPairing (Real.exp 1) normalizedZetaMinus bubble = 1 := by
    simpa only [intervalIntegral.integral_of_le (Real.exp_pos 1).le,
      radialResonanceMinus, compactThresholdPairing, radialU] using normalizedZetaMinus_normalized
  have he (r : ℝ) := complexRadialDilation_ofReal (bubble_differentiable r)
  have hmneg : compactThresholdPairing (Real.exp 1) normalizedZetaMinus (fun r => -bubble r) = -1 := by
    change (∫ r in Ioc 0 (Real.exp 1), normalizedZetaMinus r * (r * -bubble r)) = -1
    simp only [mul_neg, integral_neg]
    exact congrArg Neg.neg hm
  change compactThresholdPairing _ _ _ * compactThresholdPairing _ _ _ -
    compactThresholdPairing _ _ _ * compactThresholdPairing _ _ _ = _
  simp only [he, Complex.ofReal_re, Complex.ofReal_im, hp, hmneg]
  simp [compactThresholdPairing, radialU]

/-- A quarter-unit bound on each entry relative to the normalized bubble
ensures a half-unit lower bound for the actual determinant. -/
theorem selected_jacobian_gap_of_four_rows (v : ℝ → ℂ)
    (ha : |(scaleColumn v).1 - 1| ≤ 1/4)
    (hc : |(scaleColumn v).2| ≤ 1/4)
    (hb : |(phaseColumn v).1| ≤ 1/4)
    (hd : |(phaseColumn v).2 + 1| ≤ 1/4) :
    1/2 ≤ |selectedJacobian v| := by
  have ha' := (abs_le.mp ha).1
  have hd' := (abs_le.mp hd).2
  have hc' := mul_le_mul hc hb (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 1/4)
  rw [← abs_mul] at hc'
  have hdiag := mul_le_mul (a := (3/4 : ℝ)) (b := (scaleColumn v).1)
    (c := (3/4 : ℝ)) (d := -(phaseColumn v).2) (by linarith) (by linarith)
    (by norm_num) (by linarith)
  have hoff := (abs_le.mp hc').1
  unfold selectedJacobian modulationArea
  apply le_trans _ (neg_le_abs _)
  nlinarith

#print axioms scale_column_as_zeroth_moments
#print axioms compact_moment_dilation_adjoint
#print axioms selected_jacobian_at_hartree_bubble
#print axioms selected_jacobian_gap_of_four_rows
end HBL.TypeIIDynamicSelection
