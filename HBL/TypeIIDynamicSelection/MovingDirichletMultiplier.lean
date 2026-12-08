import HBL.TypeIIDynamicSelection.MovingPhaseHessianGain
import HBL.MonopoleFredholmDecay
import HBL.TypeIIDynamicSelection.ActualHartreeRieszMeasurability
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic

/-! The local matrix multiplying the derivative of the test in the radial
gradient of the corrected Hessian. The matrix acts on a general complex
input derivative. -/
noncomputable section
open Set MeasureTheory
namespace HBL.TypeIIDynamicSelection.MovingDirichletMultiplier
open HBL.Modulation HBL.Modulation.Monopole HBL.Modulation.AffineTail
open MovingPhaseCorePotential

/-- The local matrix in DN(U), with its actual nonlocal background coefficient. -/
def localMatrix (U : ℝ → ℂ) (r : ℝ) (k : ℂ) : ℂ :=
  (radialHartreePotential (fun x => ‖U x‖^4) r : ℂ) * actualHartreeComplexCubicLinear (U r) k

/-- Local matrix of the full first-phase operator, applied to a complex gradient k. -/
def firstLocalMatrix (R r : ℝ) (k : ℂ) : ℂ :=
  (radialHartreePotential (fun x => bubble x^4) r : ℂ) *
    ((2*bubble r*core R r : ℝ) * (⟨k.im,k.re⟩ : ℂ))

/-- The coefficient obtained when the radial derivative hits the input of
the direct local multiplication in the first-order corrected Hessian. -/
def gradientMultiplier (R b r : ℝ) (k : ℂ) : ℂ :=
  localMatrix (field R b) r k - localMatrix (fun x => (bubble x : ℂ)) r k -
    (b:ℂ) * firstLocalMatrix R r k

private theorem kjet (w B b : ℝ) (k : ℂ) :
    actualHartreeComplexCubicLinear (⟨w,b*B⟩ : ℂ) k =
      actualHartreeComplexCubicLinear (w:ℂ) k +
      (b:ℂ) * ((2*w*B : ℝ) * (⟨k.im,k.re⟩ : ℂ)) +
      (b:ℂ)^2 * actualHartreeComplexCubicLinear (⟨0,B⟩ : ℂ) k := by
  unfold actualHartreeComplexCubicLinear actualHartreeComplexRealPair
  simp only [Complex.sq_norm, Complex.normSq_apply]
  apply Complex.ext
  all_goals
    simp [Complex.mul_re, Complex.mul_im, pow_two]
    ring

theorem multiplier_identity (R b r : ℝ) (k : ℂ) :
    gradientMultiplier R b r k =
      ((radialHartreePotential (fun x => ‖field R b x‖^4) r -
        radialHartreePotential (fun x => bubble x^4) r : ℝ) : ℂ) *
          actualHartreeComplexCubicLinear (field R b r) k +
      (b:ℂ)^2 * (radialHartreePotential (fun x => bubble x^4) r : ℂ) *
          actualHartreeComplexCubicLinear (⟨0,core R r⟩ : ℂ) k := by
  have hW : (fun x => ‖(bubble x : ℂ)‖^4) = (fun x => bubble x ^4) := by
    funext x
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (bubble_nonneg _)]
  unfold gradientMultiplier localMatrix firstLocalMatrix
  rw [hW, Complex.ofReal_sub]
  have hz := kjet (bubble r) (core R r) b k
  change actualHartreeComplexCubicLinear (field R b r) k = _ at hz
  rw [hz]
  ring

theorem multiplier_norm_le {s R b r : ℝ} (hs : 0 < s) (hR : 1 ≤ R) (hwin : R^2 ≤ s)
    (hb : |b| ≤ 1/s) (hr : 0 < r) (k : ℂ) :
    ‖gradientMultiplier R b r k‖ ≤ ((9792*363+36)/(s*Real.sqrt s))*‖k‖ := by
  have hR1 : 1 ≤ R^2 := by nlinarith [sq_nonneg (R-1)]
  have hs1 := hR1.trans hwin
  have hRb : |b| * R^2 ≤ 1 := (mul_le_mul_of_nonneg_left hwin (abs_nonneg b)).trans
    ((le_div_iff₀ hs).1 hb)
  have hW := bubble_nonneg r
  have hW1 := bubble_le_one r
  have hU : ‖field R b r‖ ≤ 11 := by
    have h := Complex.norm_le_abs_re_add_abs_im (field R b r)
    change ‖field R b r‖ ≤ |bubble r| + |b * core R r| at h
    rw [abs_of_nonneg hW, abs_mul] at h
    have hg := mul_le_mul_of_nonneg_left
      (MovingPhaseHessianGain.relative_core hR hr) (abs_nonneg b)
    have hsmall := mul_le_mul_of_nonneg_right hRb hW
    nlinarith only [h,hg,hsmall,hW1]
  have hDp := (actual_Hartree_complex_Taylor_polynomial_bounds _ k
    (by norm_num : (0:ℝ) ≤ 11) (norm_nonneg _) hU le_rfl).2.2.2.1
  have fac : 0 ≤ 9792/(s*Real.sqrt s) := by positivity
  have hwout := pow_le_pow_left₀ (bubble_nonneg (r/(2*R))) (bubble_le_one _) 2
  have hfac := mul_le_mul_of_nonneg_left hwout fac
  rw [one_pow, mul_one] at hfac
  have prow := (parabolic_row_gain hs hR hwin hb hr).trans hfac
  have wpot := radialHartreePotential_bubble_four hr
  have hsqrt := Real.sqrt_pos.mpr hs
  have hwB : bubble r * |core R r| ≤ 2 := by
    apply (mul_le_mul_of_nonneg_left (core_growth R r hr) hW).trans
    unfold bubble
    rw [show (Real.sqrt (1+r^2))⁻¹ * (2*Real.sqrt (1+r^2)) = 2 by
      field_simp [ne_of_gt (Real.sqrt_pos.2 (show (0:ℝ)<1+r^2 by positivity))]]
  have hwB2 := pow_le_pow_left₀ (mul_nonneg hW (abs_nonneg _)) hwB 2
  rw [mul_pow, sq_abs] at hwB2
  have hI : ‖(⟨0,core R r⟩ : ℂ)‖ ≤ |core R r| := by
    simpa using Complex.norm_le_abs_re_add_abs_im (⟨0,core R r⟩ : ℂ)
  have hDI := (actual_Hartree_complex_Taylor_polynomial_bounds _ k
    (abs_nonneg _) (norm_nonneg _) hI le_rfl).2.2.2.1
  rw [sq_abs] at hDI
  have d1 : ‖((radialHartreePotential (fun x => ‖field R b x‖^4) r -
      radialHartreePotential (fun x => bubble x^4) r : ℝ):ℂ) *
        actualHartreeComplexCubicLinear (field R b r) k‖ ≤
      (9792/(s*Real.sqrt s))*(363*‖k‖) := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,wpot]
    exact mul_le_mul prow (by norm_num at hDp; exact hDp) (norm_nonneg _) fac
  have hb2 := pow_le_pow_left₀ (abs_nonneg b) hb 2
  rw [sq_abs] at hb2
  have hsqr : Real.sqrt s ≤ s := by
    apply (Real.sqrt_le_iff).2
    exact ⟨hs.le, by nlinarith [mul_nonneg hs.le (sub_nonneg.mpr hs1)]⟩
  have hbr : b^2 ≤ 1/(s*Real.sqrt s) := hb2.trans (by
    rw [div_pow, one_pow]
    exact one_div_le_one_div_of_le (mul_pos hs hsqrt)
      (by simpa only [pow_two] using mul_le_mul_of_nonneg_left hsqr hs.le))
  have d2 : ‖(b:ℂ)^2*(radialHartreePotential (fun x => bubble x^4) r:ℂ) *
        actualHartreeComplexCubicLinear (⟨0,core R r⟩ : ℂ) k‖ ≤
      36*(1/(s*Real.sqrt s))*‖k‖ := by
    rw [norm_mul, norm_mul, norm_pow, wpot, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, abs_of_nonneg (by positivity : 0 ≤ 3*bubble r^2)]
    calc
      _ ≤ _ := mul_le_mul_of_nonneg_left hDI (by positivity : 0 ≤ b^2*(3*bubble r^2))
      _ = b^2*(9*(bubble r^2*core R r^2))*‖k‖ := by ring
      _ ≤ (1/(s*Real.sqrt s))*(9*(2:ℝ)^2)*‖k‖ :=
        mul_le_mul_of_nonneg_right (mul_le_mul hbr
          (mul_le_mul_of_nonneg_left hwB2 (by norm_num)) (by positivity) (by positivity)) (norm_nonneg _)
      _ = _ := by ring
  rw [multiplier_identity]
  exact ((norm_add_le _ _).trans (add_le_add d1 d2)).trans_eq (by ring)

private theorem multiplier_measurable (R b : ℝ) (k : ℝ → ℂ) (hk : Measurable k) :
    Measurable (fun r => gradientMultiplier R b r (k r)) := by
  have hW : Measurable bubble := bubble_contDiff_infty.continuous.measurable
  have hc := (core_continuous R).measurable
  have hU : Measurable (field R b) := by
    have he : field R b = fun x => (bubble x : ℂ) +
        (((b * core R x : ℝ) : ℂ) * Complex.I) := by
      funext x
      apply Complex.ext <;> simp [field]
    rw [he]
    fun_prop
  have hi : Measurable (fun x => (⟨0,core R x⟩ : ℂ)) := by
    have he : (fun x => (⟨0,core R x⟩ : ℂ)) =
        fun x => ((core R x : ℂ) * Complex.I) := by
      funext x
      apply Complex.ext <;> simp
    rw [he]
    fun_prop
  have hP := actual_radialHartreePotential_measurable _ (hU.norm.pow_const 4)
  have hP0 := actual_radialHartreePotential_measurable _ (hW.pow_const 4)
  have hD (f : ℝ → ℂ) (hf : Measurable f) :
      Measurable (fun r => actualHartreeComplexCubicLinear (f r) (k r)) := by
    unfold actualHartreeComplexCubicLinear actualHartreeComplexRealPair
    fun_prop
  simp_rw [multiplier_identity]
  exact ((Complex.measurable_ofReal.comp (hP.sub hP0)).mul (hD _ hU)).add
    ((measurable_const.mul (Complex.measurable_ofReal.comp hP0)).mul (hD _ hi))

/-- The radial three-dimensional Dirichlet L² multiplier bound, written
in the coordinate r k(r) on the positive half-line. In particular k may
be the radial derivative of any smooth finite-energy complex test. -/
theorem multiplier_dirichlet_L2 (k : ℝ → ℂ) (hk : Measurable k) {s R b : ℝ}
    (hs : 0 < s) (hR : 1 ≤ R) (hwin : R^2 ≤ s) (hb : |b| ≤ 1/s) :
    eLpNorm (fun r : ℝ => (r : ℂ)*gradientMultiplier R b r (k r)) 2 (volume.restrict (Ioi 0)) ≤
      ENNReal.ofReal ((9792*363+36)/(s*Real.sqrt s)) *
        eLpNorm (fun r : ℝ => (r : ℂ)*k r) 2 (volume.restrict (Ioi 0)) := by
  have hout := Complex.measurable_ofReal.mul (multiplier_measurable R b k hk)
  have hin := Complex.measurable_ofReal.mul hk
  have hdom : ∀ᵐ r : ℝ ∂volume.restrict (Ioi 0), ‖(r:ℂ)*gradientMultiplier R b r (k r)‖ ≤
      ((9792*363+36)/(s*Real.sqrt s))*‖(r:ℂ)*k r‖ := by
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioi] with r hr
    rw [norm_mul, norm_mul]
    exact (mul_le_mul_of_nonneg_left (multiplier_norm_le hs hR hwin hb hr (k r))
      (norm_nonneg (r:ℂ))).trans_eq (by ring)
  apply eLpNorm_le_mul_eLpNorm_of_ae_le_mul
  all_goals first | exact hout.aestronglyMeasurable | exact hin.aestronglyMeasurable | exact hdom

#print axioms multiplier_identity
#print axioms multiplier_norm_le
#print axioms multiplier_dirichlet_L2
end HBL.TypeIIDynamicSelection.MovingDirichletMultiplier
