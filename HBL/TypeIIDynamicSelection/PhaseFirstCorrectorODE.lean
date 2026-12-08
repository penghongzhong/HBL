import HBL.MonopoleRadialLinearization
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! The origin-normalized imaginary first correction of the dynamic Hartree bubble.
The conjugated unknown uses a smooth numerator, including at radius zero. -/
noncomputable section
open HBL.Modulation HBL.Modulation.AffineTail
namespace HBL.TypeIIDynamicSelection.PhaseFirstCorrectorODE

private def num (r : ℝ) : ℝ :=
  r^3/4 + (1-r^2)*Real.arctan r + r*Real.log (1+r^2) - r
private def numD (r : ℝ) : ℝ :=
  3*r^2/4 - 2*r*Real.arctan r + Real.log (1+r^2)

private theorem one_sq (r : ℝ) :
    HasDerivAt (fun x : ℝ => 1 + x^2) (2*r) r := by
  apply ((hasDerivAt_const r (1:ℝ)).add ((hasDerivAt_id r).pow 2)).congr_deriv
  simp

private theorem num_hasDeriv (r : ℝ) : HasDerivAt num (numD r) r := by
  have h := hasDerivAt_id r
  have hpos : (1+r^2:ℝ) ≠ 0 := ne_of_gt (by positivity)
  have hq := one_sq r
  have hA := Real.hasDerivAt_arctan r
  have hd := (((h.pow 3).div_const 4).add
    (((hasDerivAt_const r (1:ℝ)).sub (h.pow 2)).mul hA)).add (h.mul (hq.log hpos))
  apply (hd.sub h).congr_deriv
  change (3*r^(3-1)*1/4 + ((0-2*r^(2-1)*1)*Real.arctan r +
      (1-r^2)*(1/(1+r^2))) + (1*Real.log (1+r^2) + r*(2*r/(1+r^2))))-1 = numD r
  unfold numD
  field_simp [hpos]
  ring

private theorem numD_hasDeriv (r : ℝ) :
    HasDerivAt numD (3*r/2 - 2*Real.arctan r) r := by
  have h := hasDerivAt_id r
  have hpos : (1+r^2:ℝ) ≠ 0 := ne_of_gt (by positivity)
  have hd := ((((h.pow 2).const_mul 3).div_const 4).sub
    ((h.const_mul 2).mul (Real.hasDerivAt_arctan r))).add ((one_sq r).log hpos)
  apply hd.congr_deriv
  change 3*(2*r^(2-1)*1)/4 - ((2*1)*Real.arctan r +
    (2*r)*(1/(1+r^2))) + 2*r/(1+r^2) = _
  field_simp [hpos]
  ring

private def wind (r : ℝ) : ℝ := -r * bubble r / (1+r^2)

private theorem bubble_hasDeriv (r : ℝ) : HasDerivAt bubble (wind r) r := by
  have hp : (0:ℝ) < 1+r^2 := by positivity
  have hn := (Real.sqrt_pos.2 hp).ne'
  have hd := ((one_sq r).sqrt hp.ne').inv hn
  apply hd.congr_deriv
  calc
    _ = -r * (Real.sqrt (1+r^2))⁻¹ / Real.sqrt (1+r^2)^2 := by
      field_simp [hn]
      ring
    _ = wind r := by rw [Real.sq_sqrt hp.le]; rfl

private theorem wind_hasDeriv (r : ℝ) :
    HasDerivAt wind ((2*r^2-1)*bubble r/(1+r^2)^2) r := by
  have hp : (0:ℝ) < 1+r^2 := by positivity
  have hd := (((hasDerivAt_id r).neg).mul (bubble_hasDeriv r)).div (one_sq r) hp.ne'
  apply hd.congr_deriv
  change ((-1*bubble r + -r*wind r)*(1+r^2) - (-r*bubble r)*(2*r)) /
    (1+r^2)^2 = _
  unfold wind
  field_simp [hp.ne']
  ring

/-- The regular extension of the appendix formula, with its prescribed value at zero. -/
def firstPhaseCorrector (r : ℝ) : ℝ :=
  if r = 0 then 0 else bubble r *
    (r^2/4 - r*Real.arctan r + Real.log (1+r^2) + Real.arctan r/r - 1)

@[simp] theorem firstPhaseCorrector_zero : firstPhaseCorrector 0 = 0 := by
  simp [firstPhaseCorrector]

private theorem conjugated_eq :
    (fun r => r * firstPhaseCorrector r) = fun r => bubble r * num r := by
  funext r
  by_cases hr : r = 0
  · subst r
    simp [num]
  · simp [firstPhaseCorrector, hr, num]
    field_simp [hr]
    ring

private theorem quotient_eq : firstPhaseCorrector = fun x => (bubble x * num x) / x := by
  funext x
  by_cases hx : x = 0
  · simp [hx]
  · have h := congrFun conjugated_eq x
    exact (eq_div_iff hx).2 (by simpa only [mul_comm (firstPhaseCorrector x) x] using h)

private theorem firstD :
    deriv (fun x => bubble x * num x) =
      fun x => wind x * num x + bubble x * numD x := by
  funext x
  exact ((bubble_hasDeriv x).mul (num_hasDeriv x)).deriv

/-- The normalization is the actual continuous limit of the positive-radius formula. -/
theorem firstPhaseCorrector_continuous_origin : ContinuousAt firstPhaseCorrector 0 := by
  have hd : HasDerivAt (fun x => bubble x * num x) 0 0 := by
    apply ((bubble_hasDeriv 0).mul (num_hasDeriv 0)).congr_deriv
    simp [numD, num, wind]
  have hc := hd.continuousAt_div
  have he : Function.update
      (fun x => (bubble x * num x - bubble 0 * num 0) / (x - 0)) 0 0 =
        firstPhaseCorrector := by
    funext x
    by_cases hx : x = 0
    · subst x
      simp only [Function.update_self, firstPhaseCorrector_zero]
    · simp [Function.update_of_ne hx, quotient_eq, num]
  simpa only [he] using hc

/-- A continuous radial profile on all of ℝ, including the removable origin. -/
theorem firstPhaseCorrector_continuous : Continuous firstPhaseCorrector := by
  apply continuous_iff_continuousAt.2
  intro r
  by_cases hr : r = 0
  · subst r
    exact firstPhaseCorrector_continuous_origin
  · rw [quotient_eq]
    exact (((bubble_hasDeriv r).mul (num_hasDeriv r)).continuousAt.div continuousAt_id hr)

/-- The manuscript's exact driven imaginary channel with its actual Hartree
potential. Written after unitary radial conjugation, the right side is
the scale resonance r ΛW. -/
theorem phaseCorrector_conjugated_equation (r : ℝ) :
    hMinusApply (fun x => x * firstPhaseCorrector x) r =
      r * dilationGenerator bubble r := by
  rw [conjugated_eq]
  have hsecond := (((wind_hasDeriv r).mul (num_hasDeriv r)).add
    ((bubble_hasDeriv r).mul (numD_hasDeriv r))).deriv
  change deriv (fun x => wind x * num x + bubble x * numD x) r = _ at hsecond
  unfold hMinusApply potential dilationGenerator
  rw [firstD, hsecond, (bubble_hasDeriv r).deriv]
  unfold wind num numD
  have hp : (1+r^2:ℝ) ≠ 0 := ne_of_gt (by positivity)
  field_simp [hp]
  ring

/-- The unconjugated three-dimensional radial ODE on every positive radius. -/
theorem phaseCorrector_radial_equation {r : ℝ} (hr : 0 < r) :
    -HBL.Modulation.Monopole.radialLaplacian firstPhaseCorrector r -
      potential r * firstPhaseCorrector r = dilationGenerator bubble r := by
  have eqn := phaseCorrector_conjugated_equation r
  rw [conjugated_eq] at eqn
  unfold hMinusApply at eqn
  have hq : ∀ x : ℝ, 0 < x → DifferentiableAt ℝ (fun t => bubble t * num t) x :=
    fun x _ => ((bubble_hasDeriv x).mul (num_hasDeriv x)).differentiableAt
  have hq2 : DifferentiableAt ℝ (deriv (fun t => bubble t * num t)) r := by
    rw [firstD]
    exact (((wind_hasDeriv r).mul (num_hasDeriv r)).add
      ((bubble_hasDeriv r).mul (numD_hasDeriv r))).differentiableAt
  rw [quotient_eq, HBL.Modulation.Monopole.radialLaplacian_div_radius _ hq hr hq2]
  calc
    _ = (-deriv (deriv (fun t => bubble t * num t)) r -
          potential r * (bubble r * num r)) / r := by ring
    _ = dilationGenerator bubble r := by
      rw [eqn]
      exact mul_div_cancel_left₀ _ hr.ne'


#print axioms firstPhaseCorrector_zero
#print axioms firstPhaseCorrector_continuous_origin
#print axioms firstPhaseCorrector_continuous
#print axioms phaseCorrector_conjugated_equation
#print axioms phaseCorrector_radial_equation

end HBL.TypeIIDynamicSelection.PhaseFirstCorrectorODE
