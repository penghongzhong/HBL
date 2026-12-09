import HBL.TypeIIDynamicSelection.DynamicMassRadius
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Real.Pi.Bounds

/-! Exact mass and current of the physical radial bubble dressed by the
quadratic phase. These are identities for a spatial snapshot. -/

noncomputable section
open Set MeasureTheory Filter
namespace HBL.TypeIIDynamicSelection.DynamicMassRadius

def massFraction : ℝ := 1 - Real.pi/4

def radialAmplitude (ℓ r : ℝ) : ℝ := r * √ℓ / √(ℓ^2+r^2)

def bubbleMass (ℓ r : ℝ) : ℝ := ℓ*r - ℓ^2 * Real.arctan (r/ℓ)

def phaseK (y : ℝ) : ℝ :=
  y^2/4 - y*Real.arctan y + Real.log (1+y^2) + Real.arctan y/y - 1

def matchedAngle (ℓ r : ℝ) : ℝ := 2 * ℓ * √ℓ * phaseK (r/ℓ)

def polarField (A θ : ℝ → ℝ) (x : ℝ) : ℂ :=
  (A x * Real.cos (θ x) : ℝ) + (A x * Real.sin (θ x) : ℝ) * Complex.I

def matchedField (ℓ r : ℝ) : ℂ := polarField (radialAmplitude ℓ) (matchedAngle ℓ) r

theorem polar_density (A θ : ℝ → ℝ) (x : ℝ) : ‖polarField A θ x‖^2 = (A x)^2 := by
  simp [Complex.sq_norm,Complex.normSq_apply,polarField]
  simp only [← Complex.ofReal_cos, ← Complex.ofReal_sin, Complex.ofReal_re]
  linear_combination (A x)^2 * Real.sin_sq_add_cos_sq (θ x)

theorem polar_current {A θ : ℝ → ℝ} {x w : ℝ} (ha : DifferentiableAt ℝ A x)
    (hj : HasDerivAt θ w x) :
    (star (polarField A θ x) * deriv (polarField A θ) x).im = (A x)^2 * w := by
  have dr := (ha.hasDerivAt.mul hj.cos).ofReal_comp
  have di := (ha.hasDerivAt.mul hj.sin).ofReal_comp
  have hd : HasDerivAt (polarField A θ) _ x := dr.add (di.mul_const Complex.I)
  rw [hd.deriv]
  simp [Complex.mul_im,Complex.mul_re,polarField]
  simp only [← Complex.ofReal_cos, ← Complex.ofReal_sin, Complex.ofReal_re]
  linear_combination (A x)^2 * w * Real.sin_sq_add_cos_sq (θ x)

theorem amplitude_sq {ℓ : ℝ} (hℓ : 0 < ℓ) (r : ℝ) :
    radialAmplitude ℓ r ^ 2 = ℓ*r^2/(ℓ^2+r^2) := by
  have hp : 0 ≤ ℓ^2+r^2 := by positivity
  simp [radialAmplitude, div_pow, mul_pow, Real.sq_sqrt hℓ.le, Real.sq_sqrt hp, mul_comm]

theorem matched_mass {ℓ : ℝ} (hℓ : 0 < ℓ) (R : ℝ) :
    massInside (fun _ => matchedField ℓ) 0 R = bubbleMass ℓ R := by
  have hd (r : ℝ) : HasDerivAt (bubbleMass ℓ) (ℓ*r^2/(ℓ^2+r^2)) r := by
    apply (((hasDerivAt_id r).const_mul ℓ).sub
       ((((hasDerivAt_id r).div_const ℓ).arctan).const_mul (ℓ^2))).congr_deriv
    dsimp
    field_simp
    ring
  have hc : Continuous (fun r : ℝ => ℓ*r^2/(ℓ^2+r^2)) := by
    fun_prop (disch := intro x; positivity)
  change (∫ x in (0:ℝ)..R, ‖polarField (radialAmplitude ℓ) (matchedAngle ℓ) x‖^2) = _
  rw [intervalIntegral.integral_congr (g := fun r => ℓ*r^2/(ℓ^2+r^2))
    (fun r _ => (polar_density (radialAmplitude ℓ) (matchedAngle ℓ) r).trans (amplitude_sq hℓ r)),
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => hd r) (hc.intervalIntegrable _ _)]
  simp [bubbleMass]

private theorem phaseK_derivative {y : ℝ} (hy : 0 < y) :
    HasDerivAt phaseK (y/2+1/y-(1+1/y^2)*Real.arctan y) y := by
  have jt := Real.hasDerivAt_arctan y
  have h := (((((hasDerivAt_id y).pow 2).div_const 4).sub ((hasDerivAt_id y).mul jt)).add
    ((((hasDerivAt_id y).pow 2).const_add 1).log (by dsimp; positivity))).add
    (jt.div (hasDerivAt_id y) hy.ne')
  apply (h.sub_const 1).congr_deriv
  dsimp
  field_simp
  ring

/-- The matched phase carries exactly the current required by a quadratic
shrinkage clock at every positive radius. -/
theorem matched_current {ℓ r : ℝ} (hℓ : 0 < ℓ) (hr : 0 < r) :
    current (fun _ => matchedField ℓ) 0 r =
      √ℓ * deriv (fun q => bubbleMass q r) ℓ := by
  let y := r/ℓ
  have hy : 0 < y := div_pos hr hℓ
  have ha : DifferentiableAt ℝ (radialAmplitude ℓ) r := by
    unfold radialAmplitude
    have hn : 0 < ℓ^2+r^2 := by positivity
    exact ((differentiableAt_id.mul_const _).div
      ((((differentiableAt_id.pow 2).const_add _)).sqrt hn.ne') (Real.sqrt_pos.mpr hn).ne')
  have hθ := ((phaseK_derivative hy).comp r ((hasDerivAt_id r).div_const ℓ)).const_mul (2*ℓ*√ℓ)
  have hm : HasDerivAt (fun q => bubbleMass q r) _ ℓ :=
    ((hasDerivAt_id ℓ).mul_const r).sub (((hasDerivAt_id ℓ).pow 2).mul
      (((hasDerivAt_const ℓ r).div (hasDerivAt_id ℓ) hℓ.ne').arctan))
  change (star (polarField (radialAmplitude ℓ) (matchedAngle ℓ) r) * deriv (polarField (radialAmplitude ℓ) (matchedAngle ℓ)) r).im = _
  rw [polar_current ha (show HasDerivAt (matchedAngle ℓ) _ r from hθ), amplitude_sq hℓ, hm.deriv]
  dsimp [y]
  field_simp
  ring

/-- At the mass radius the signed current and the transverse derivative have
the same sign. Their ratio is exactly the square root of the bubble scale. -/
theorem matched_radius_calibration {ℓ : ℝ} (hℓ : 0 < ℓ) :
    massInside (fun _ => matchedField ℓ) 0 ℓ = massFraction*ℓ^2 ∧
    transverse massFraction (fun _ => matchedField ℓ) 0 ℓ = (3-Real.pi)*ℓ/2 ∧
    transverse massFraction (fun _ => matchedField ℓ) 0 ℓ < 0 ∧
    current (fun _ => matchedField ℓ) 0 ℓ /
      transverse massFraction (fun _ => matchedField ℓ) 0 ℓ = √ℓ := by
  have htr : transverse massFraction (fun _ => matchedField ℓ) 0 ℓ = (3-Real.pi)*ℓ/2 := by
    unfold transverse matchedField
    rw [polar_density, amplitude_sq hℓ]
    unfold massFraction
    field_simp
    ring
  have hn : (3-Real.pi)*ℓ/2 < 0 := by nlinarith [mul_neg_of_neg_of_pos (sub_neg.mpr Real.pi_gt_three) hℓ]
  refine ⟨?_,htr,htr.trans_lt hn,?_⟩
  · rw [matched_mass hℓ]
    simp [bubbleMass, massFraction, hℓ.ne', Real.arctan_one]
    ring
  · rw [matched_current hℓ hℓ, htr]
    apply (div_eq_iff hn.ne).2
    have hm : HasDerivAt (fun q => bubbleMass q ℓ) _ ℓ :=
      ((hasDerivAt_id ℓ).mul_const ℓ).sub (((hasDerivAt_id ℓ).pow 2).mul
        (((hasDerivAt_const ℓ ℓ).div (hasDerivAt_id ℓ) hℓ.ne').arctan))
    rw [hm.deriv]
    dsimp
    simp only [div_self hℓ.ne',Real.arctan_one]
    field_simp [hℓ.ne']
    ring

#print axioms polar_density
#print axioms polar_current
#print axioms amplitude_sq
#print axioms matched_mass
#print axioms matched_current
#print axioms matched_radius_calibration
end HBL.TypeIIDynamicSelection.DynamicMassRadius
