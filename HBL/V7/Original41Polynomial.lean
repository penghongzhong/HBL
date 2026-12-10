module
public import HBL.V7.Original41Calculus
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
The four bilinear operations are kept separate. In particular no bound on
the full nonlinearity, any of its derivatives, or its remainder is a datum.
All spaces and operators are real even when the fields are complex-valued.
-/
@[expose] public section
noncomputable section
namespace HBL.V7.Item41

structure Factors (E D F P : Type*)
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup D] [NormedSpace ℝ D]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup P] [NormedSpace ℝ P] where
  pair : E →L[ℝ] E →L[ℝ] D
  dens : D →L[ℝ] D →L[ℝ] F
  cube : D →L[ℝ] E →L[ℝ] E
  riesz : F →L[ℝ] P
  act : P →L[ℝ] E →L[ℝ] E

namespace Factors
variable {E D F P : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup P] [NormedSpace ℝ P]
  (A : Factors E D F P)

def square (v : E) := A.pair v v
def quartic (v : E) := A.dens (A.square v) (A.square v)
def cubic (v : E) := A.cube (A.square v) v
def N (v : E) := A.act (A.riesz (A.quartic v)) (A.cubic v)

def dSquare (v h : E) := A.pair v h + A.pair h v
def dQuartic (v h : E) :=
  A.dens (A.square v) (A.dSquare v h) + A.dens (A.dSquare v h) (A.square v)
def dCubic (v h : E) := A.cube (A.square v) h + A.cube (A.dSquare v h) v
def linearPart (v h : E) :=
  A.act (A.riesz (A.quartic v)) (A.dCubic v h) +
  A.act (A.riesz (A.dQuartic v h)) (A.cubic v)

theorem square_control : Controlled A.square :=
  Controlled.prod A.pair controlled_id controlled_id

theorem quartic_control : Controlled A.quartic :=
  Controlled.prod A.dens A.square_control A.square_control

theorem cubic_control : Controlled A.cubic :=
  Controlled.prod A.cube A.square_control controlled_id

theorem polynomial_control : Controlled A.N :=
  Controlled.prod A.act (A.quartic_control.post A.riesz) A.cubic_control

theorem square_deriv (v h : E) : fderiv ℝ A.square v h = A.dSquare v h := by
  have hi : fderiv ℝ (fun x : E => x) v = ContinuousLinearMap.id ℝ E := (hasFDerivAt_id v).fderiv
  unfold square
  rw [A.pair.fderiv_of_bilinear (controlled_id.diff v) (controlled_id.diff v),
    hi]
  rfl

theorem quartic_deriv (v h : E) : fderiv ℝ A.quartic v h = A.dQuartic v h := by
  unfold quartic
  rw [A.dens.fderiv_of_bilinear (A.square_control.diff v) (A.square_control.diff v)]
  simp only [add_apply, ContinuousLinearMap.precompR_apply, ContinuousLinearMap.precompL_apply,
    ContinuousLinearMap.compL_apply, ContinuousLinearMap.comp_apply,
    A.square_deriv, dQuartic]

theorem cubic_deriv (v h : E) : fderiv ℝ A.cubic v h = A.dCubic v h := by
  have hi : fderiv ℝ (fun x : E => x) v = ContinuousLinearMap.id ℝ E := (hasFDerivAt_id v).fderiv
  unfold cubic
  rw [A.cube.fderiv_of_bilinear (A.square_control.diff v) (controlled_id.diff v)]
  simp only [add_apply, ContinuousLinearMap.precompR_apply, ContinuousLinearMap.precompL_apply,
    ContinuousLinearMap.compL_apply, ContinuousLinearMap.comp_apply,
    A.square_deriv, dCubic, hi, ContinuousLinearMap.id_apply]

theorem real_deriv (v h : E) : fderiv ℝ A.N v h = A.linearPart v h := by
  have hr : HasFDerivAt (fun w => A.riesz (A.quartic w))
      (A.riesz.comp (fderiv ℝ A.quartic v)) v :=
    A.riesz.hasFDerivAt.comp v (A.quartic_control.diff v).hasFDerivAt
  unfold N
  rw [(A.act.hasFDerivAt_of_bilinear hr (A.cubic_control.diff v).hasFDerivAt).fderiv]
  simp only [add_apply, ContinuousLinearMap.precompR_apply, ContinuousLinearMap.precompL_apply,
    ContinuousLinearMap.compL_apply, ContinuousLinearMap.comp_apply,
    A.quartic_deriv, A.cubic_deriv, linearPart]

def Q (v h : E) := A.N (v+h) - A.N v - A.linearPart v h

theorem Q_eq (v h : E) : A.Q v h = remainder A.N v h := by
  rw [remainder,real_deriv]
  rfl

/-- Uniform in the background on the full radius M ball. -/
theorem polynomial_remainder (M : ℝ) (hM : 0 ≤ M) :
    (∀ v, HasFDerivAt A.N (fderiv ℝ A.N v) v) ∧
    (∀ v h, fderiv ℝ A.N v h = A.linearPart v h) ∧
    ∃ C : ℝ, 0 < C ∧ ∀ v q p : E, ‖v‖ ≤ M → ‖q‖ + ‖p‖ ≤ 1 →
      ‖A.Q v q‖ ≤ C*‖q‖^2 ∧
      ‖A.Q v q - A.Q v p‖ ≤ C*(‖q‖+‖p‖)*‖q-p‖ := by
  obtain ⟨C,hC,h⟩ := A.polynomial_control.remainder_bounds M hM
  refine ⟨fun v => (A.polynomial_control.diff v).hasFDerivAt, A.real_deriv,
    C,hC,fun v q p hv hp => ?_⟩
  simpa only [Q_eq] using h v q p hv hp

#print axioms polynomial_control
#print axioms real_deriv
#print axioms polynomial_remainder
end Factors
end HBL.V7.Item41
