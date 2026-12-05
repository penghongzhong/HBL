import HBL.V7.PhaseThreshold
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

/-!
Original v7 environment 15: the explicit first phase correction.
This file proves its exact positive-radius conjugated equation,
including both differentiated rational/arctangent identities.
The endpoint expansions and physical homogeneous Sobolev exclusion
are separate remaining obligations.
-/
noncomputable section
open Filter Topology
namespace HBL.V7.Phase

def Q (r : ℝ) : ℝ :=
  r^2/4 - r*Real.arctan r + Real.log (1+r^2) + Real.arctan r/r - 1

def QD (r : ℝ) : ℝ :=
  r/2 + r⁻¹ - (1+(r⁻¹)^2)*Real.arctan r

def QDD (r : ℝ) : ℝ :=
  1/2 - 2/r^2 + 2*Real.arctan r/r^3

theorem Q_deriv (r : ℝ) (hr : r ≠ 0) :
    HasDerivAt Q (QD r) r := by
  have hi := hasDerivAt_id r
  have hpow : HasDerivAt (fun x : ℝ => x^2) (2*r) r := by
    convert hi.pow 2 using 1
    norm_num
  have hsum : HasDerivAt (fun x : ℝ => 1+x^2) (2*r) r := by
    convert (hasDerivAt_const r (1 : ℝ)).add hpow using 1
    norm_num
  have hpos : 0 < 1+r^2 := by positivity
  have ha := Real.hasDerivAt_arctan r
  have h := (((hpow.div_const 4).sub (hi.mul ha)).add
    (hsum.log hpos.ne')).add (ha.div hi hr)
  have h' := h.sub (hasDerivAt_const r (1 : ℝ))
  change HasDerivAt Q
    (2*r/4 - (1*Real.arctan r+r*(1/(1+r^2))) +
      2*r/(1+r^2) + ((1/(1+r^2))*r-Real.arctan r*1)/r^2-0) r at h'
  convert h' using 1
  unfold QD
  field_simp [hr,hpos.ne']
  ring

theorem QD_deriv (r : ℝ) (hr : r ≠ 0) :
    HasDerivAt QD (QDD r) r := by
  have hi := hasDerivAt_id r
  have hinv := hi.inv hr
  have hsum := (hasDerivAt_const r (1 : ℝ)).add (hinv.pow 2)
  have ha := Real.hasDerivAt_arctan r
  have h := ((hi.div_const 2).add hinv).sub (hsum.mul ha)
  have hpos : 0 < 1+r^2 := by positivity
  change HasDerivAt QD
    (1/2 + (-1/r^2) -
      ((0+2*r⁻¹^1*(-1/r^2))*Real.arctan r+
      (1+(r⁻¹)^2)*(1/(1+r^2)))) r at h
  convert h using 1
  unfold QDD
  field_simp [hr,hpos.ne']
  ring

/-- Exact product differentiation for the radial conjugate of the first
correction. The local source is the original scaling resonance r ΛW. -/
def scalingSource (r : ℝ) : ℝ :=
  r*(1-r^2)/(2*(root r)^3)

theorem Q_source_identity (r : ℝ) (hr : r ≠ 0) :
    -2*phiD r*QD r-phi r*QDD r = scalingSource r := by
  unfold phiD phi QD QDD scalingSource
  have hs := root_sq r
  field_simp [hr,(root_pos r).ne']
  ring_nf at hs ⊢
  nlinarith [congrArg (fun z : ℝ => z * r^2) hs,
    congrArg (fun z : ℝ => z * r * Real.arctan r) hs, hs]

def correction (β r : ℝ) : ℝ := β*phi r*Q r

theorem correction_deriv (β r : ℝ) (hr : r ≠ 0) :
    HasDerivAt (correction β)
      (β*(phiD r*Q r+phi r*QD r)) r := by
  have h := ((phi_deriv r).mul (Q_deriv r hr)).const_mul β
  convert h using 1
  · funext x
    unfold correction
    ring

theorem correction_second (β r : ℝ) (hr : r ≠ 0) :
    deriv (deriv (correction β)) r =
      β*((-pot r*phi r)*Q r+2*phiD r*QD r+phi r*QDD r) := by
  have h := (((phiD_deriv r).mul (Q_deriv r hr)).add
    ((phi_deriv r).mul (QD_deriv r hr))).const_mul β
  have he : (deriv (correction β)) =ᶠ[nhds r]
      (fun x => β*(phiD x*Q x+phi x*QD x)) := by
    filter_upwards [(isOpen_ne (continuous_id : Continuous (fun x : ℝ => x)) continuous_const).mem_nhds hr] with x hx
    exact (correction_deriv β x hx).deriv
  have h2 : HasDerivAt (deriv (correction β))
      (β*((-pot r*phi r)*Q r+2*phiD r*QD r+phi r*QDD r)) r := by
    apply (show HasDerivAt (fun x => β*(phiD x*Q x+phi x*QD x))
      (β*((-pot r*phi r)*Q r+2*phiD r*QD r+phi r*QDD r)) r from by
        convert h using 1
        ring).congr_of_eventuallyEq he
  exact h2.deriv

theorem first_phase_conjugated_equation (β r : ℝ) (hr : 0 < r) :
    Hminus (correction β) r = β*scalingSource r := by
  unfold Hminus
  rw [correction_second β r hr.ne', correction]
  linear_combination β * Q_source_identity r hr.ne'

#print axioms Q_deriv
#print axioms QD_deriv
#print axioms Q_source_identity
#print axioms correction_second
#print axioms first_phase_conjugated_equation
end HBL.V7.Phase
