import HBL.TypeIIDynamicSelection.GroundEnergyEuler
import HBL.TypeIIDynamicSelection.GroundRelativeEnergy
import HBL.TypeIIDynamicSelection.GalerkinMassErrorWork

/-! Exact conservation of the nonlinear relative energy about the stationary
bubble on every canonical Galerkin trajectory. -/
noncomputable section
open MeasureTheory Set Filter
open scoped InnerProductSpace
namespace HBL.TypeIIDynamicSelection.GroundEnergyConservation
open TerminalMassRigidity QuadraticTypeII QuadraticCriticalDilation
open QuadraticGalerkinODE QuadraticGalerkinFlow QuadraticGalerkinHierarchy QuadraticGalerkinSequence
open QuadraticGalerkinHamiltonian GalerkinMassErrorWork
open RadialHartreePotentialEnergy MovingHartreeWork GroundRelativeEnergy GroundEnergyEuler

def physicalEnergy (q : RayL2) := ‖q‖^2/2+potentialEnergy (rayField q)

theorem relative_eq (q : RayL2) :
    relativeHamiltonian (q-W)=physicalEnergy q-physicalEnergy W := by
  have hu : (fun r => rayField W r+rayField (q-W) r)=rayField q := by
    funext r
    simp only [rayField,primitive_sub,sub_div,add_sub_cancel]
  have eq := stationary_pair (l:=1) zero_lt_one (q-W)
  change work _ _=⟪W,q-W⟫_ℝ at eq
  unfold work at eq
  unfold relativeHamiltonian relativePotential physicalEnergy
  rw [hu,eq,inner_sub_right,real_inner_self_eq_norm_sq,norm_sub_sq_real,real_inner_comm W q]
  ring

theorem relative_conserved (k : ℕ) (T : ℝ) (z : Fin (count k)→ℂ) (t : ℝ) :
    relativeHamiltonian (orbit k T z t-W)=relativeHamiltonian (model (frame k) z-W) := by
  have ident (x : Fin (count k)→ℂ) : physicalEnergy (model (frame k) x)=energy (frame k) x := by
    unfold physicalEnergy energy
    rw [kinetic_model,rayField_model]
    ring
  have h := energy_conserved (frame k) (coordinate_equation k T z) t T
  rw [coordinate_start] at h
  rw [relative_eq,relative_eq,orbit,ident,ident,h]

#print axioms relative_eq
#print axioms relative_conserved
end HBL.TypeIIDynamicSelection.GroundEnergyConservation
