import HBL.TypeIIDynamicSelection.GroundEnergyEuler
import HBL.TypeIIDynamicSelection.GroundRelativeEnergy
import HBL.TypeIIDynamicSelection.GalerkinMassErrorWork

/-! Exact conservation of the nonlinear relative energy about the stationary
bubble on every canonical Galerkin trajectory. -/
noncomputable section
open MeasureTheory Set Filter
open scoped InnerProductSpace
namespace HBL.TypeIIDynamicSelection.GroundEnergyConservation
open TerminalMassRigidity QuadraticTypeII QuadraticCriticalDilation QuadraticBubbleCoordinate
open QuadraticGalerkinODE QuadraticGalerkinFlow QuadraticGalerkinHierarchy QuadraticGalerkinSequence
open QuadraticGalerkinHamiltonian GalerkinMassErrorWork
open RadialHartreePotentialEnergy MovingHartreeWork GroundRelativeEnergy GroundEnergyEuler

def physicalEnergy (q : RayL2) := ‖q‖^2/2+potentialEnergy (rayField q)

theorem relative_eq_at_scale {l : ℝ} (hl : 0<l) (q : RayL2) :
    relativeAt (ground hl) (q-ground hl)=physicalEnergy q-physicalEnergy (ground hl) := by
  have hu : (fun r => rayField (ground hl) r+rayField (q-ground hl) r)=rayField q := by
    funext r
    simp only [rayField,primitive_sub,sub_div,add_sub_cancel]
  have eq := stationary_pair hl (q-ground hl)
  change work _ _=⟪ground hl,q-ground hl⟫_ℝ at eq
  unfold work at eq
  unfold relativeAt relativePotential physicalEnergy
  rw [hu,eq,inner_sub_right,real_inner_self_eq_norm_sq,norm_sub_sq_real,real_inner_comm (ground hl) q]
  ring

theorem relative_conserved_at_scale {l : ℝ} (hl : 0<l) (k : ℕ) (T : ℝ) (z : Fin (count k)→ℂ) (t : ℝ) :
    relativeAt (ground hl) (orbit k T z t-ground hl)=relativeAt (ground hl) (model (frame k) z-ground hl) := by
  have ident (x : Fin (count k)→ℂ) : physicalEnergy (model (frame k) x)=energy (frame k) x := by
    unfold physicalEnergy energy
    rw [kinetic_model,rayField_model]
    ring
  have h := energy_conserved (frame k) (coordinate_equation k T z) t T
  rw [coordinate_start] at h
  rw [relative_eq_at_scale hl,relative_eq_at_scale hl,orbit,ident,ident,h]

theorem relative_eq (q : RayL2) :
    relativeHamiltonian (q-W)=physicalEnergy q-physicalEnergy W :=
  relative_eq_at_scale zero_lt_one q

theorem relative_conserved (k : ℕ) (T : ℝ) (z : Fin (count k)→ℂ) (t : ℝ) :
    relativeHamiltonian (orbit k T z t-W)=relativeHamiltonian (model (frame k) z-W) :=
  relative_conserved_at_scale zero_lt_one k T z t

#print axioms relative_eq_at_scale
#print axioms relative_conserved_at_scale
#print axioms relative_eq
#print axioms relative_conserved
end HBL.TypeIIDynamicSelection.GroundEnergyConservation
