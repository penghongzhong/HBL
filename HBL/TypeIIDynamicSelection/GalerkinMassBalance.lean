import HBL.TypeIIDynamicSelection.QuadraticGalerkinSequence
import HBL.TypeIIDynamicSelection.FiniteMassBalance

/-! The fixed-radius balance on the actual canonical projected Hartree fields.
The defect is its unprojected differential-equation residual, evaluated using
the projected coefficient vector field and the original Hartree potential. -/
noncomputable section
open Set MeasureTheory Filter
open scoped Topology
namespace HBL.TypeIIDynamicSelection.GalerkinMassBalance
open TerminalMassRigidity QuadraticWeakLimit QuadraticGalerkinHierarchy QuadraticGalerkinSequence
open QuadraticGalerkinHartree QuadraticGalerkinFlow FiniteMassBalance DynamicMassRadius
open HBL.Modulation.Monopole HBL.Modulation.AffineTail

def orbitField (k : ℕ) (τ : ℝ) (z : Fin (count k) → ℂ) (t r : ℝ) : ℂ :=
  energyPrimitive (orbit k τ z t) r

def orbitPotential (k : ℕ) (τ : ℝ) (z : Fin (count k) → ℂ) (t r : ℝ) : ℝ :=
  radialHartreePotential (fun y => ‖field (frame k) (coordinate k τ z t) y‖^4) r *
    ‖field (frame k) (coordinate k τ z t) r‖^2

def orbitResidual (k : ℕ) (τ : ℝ) (z : Fin (count k) → ℂ) (t r : ℝ) : ℂ :=
  projectionResidual (frame k).test (coordinate k τ z) (fun s => rhs (frame k) (coordinate k τ z s)) t r -
    Complex.I * (orbitPotential k τ z t r : ℝ) * orbitField k τ z t r

private theorem eq_synthesis (k : ℕ) (τ : ℝ) (z : Fin (count k) → ℂ) :
    orbitField k τ z = synthesis (frame k).test (coordinate k τ z) := by
  funext t r
  exact primitive_model (frame k) (coordinate k τ z t) r

theorem orbit_regularity_balance (k : ℕ) (τ : ℝ) (z : Fin (count k) → ℂ) (t R : ℝ) :
    Continuous (orbitField k τ z t) ∧
    DifferentiableAt ℝ (fun p : ℝ × ℝ => massInside (orbitField k τ z) p.1 p.2) (t,R) ∧
    HasDerivAt (fun s => massInside (orbitField k τ z) s R)
      (-2 * effectiveFlux (orbitField k τ z) (orbitResidual k τ z) t R) t := by
  let E := frame k
  let X := coordinate k τ z
  let D := fun s => rhs E (X s)
  have hx (s : ℝ) : HasDerivAt X (D s) s := coordinate_equation k τ z s
  have cx : Continuous X := continuous_iff_continuousAt.mpr (fun s => (hx s).continuousAt)
  have facts := finite_regularity_balance (φ:=E.test)
    (fun i => (E.smooth i).differentiable (by simp))
    (fun i => (contDiff_infty_iff_deriv.mp (E.smooth i)).2.differentiable (by simp))
    (fun i => (contDiff_infty_iff_deriv.mp (E.smooth i)).2.continuous_deriv (by simp))
    hx ((smooth_rhs E).continuous.comp cx) t R
  have hf := eq_synthesis k τ z
  rw [hf]
  refine ⟨facts.1, facts.2.1, ?_⟩
  have heq : effectiveFlux (synthesis E.test X) (orbitResidual k τ z) t R =
      effectiveFlux (synthesis E.test X) (projectionResidual E.test X D) t R := by
    unfold orbitResidual
    rw [hf]
    exact effectiveFlux_of_realPotential _ _ _ _ _
  rw [heq]
  exact facts.2.2

#print axioms orbit_regularity_balance
end HBL.TypeIIDynamicSelection.GalerkinMassBalance
