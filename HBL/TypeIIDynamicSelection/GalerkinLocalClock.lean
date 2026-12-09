import HBL.TypeIIDynamicSelection.GalerkinExactCalibration
import HBL.TypeIIDynamicSelection.FiniteFluxContinuity
import HBL.TypeIIDynamicSelection.LocalMassClock

/-! Unconditional realized backward clock windows on the true finite projected
Hartree equations. The backward starting time may depend on the rank. -/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace HBL.TypeIIDynamicSelection.GalerkinLocalClock
open TerminalMassRigidity QuadraticGalerkinHartree QuadraticGalerkinHierarchy
  QuadraticGalerkinSequence QuadraticGalerkinFlow GalerkinMassBalance FiniteMassBalance
  DynamicMassRadius FiniteFluxContinuity LocalMassClock GalerkinExactCalibration

theorem orbit_observations_continuous (n : ℕ) (τ : ℝ) (z : Fin (count n) → ℂ) :
    Continuous (fun p : ℝ×ℝ => orbitField n τ z p.1 p.2) ∧
    Continuous (fun p : ℝ×ℝ => effectiveFlux (orbitField n τ z) (orbitResidual n τ z) p.1 p.2) := by
  let E := frame n
  let X := coordinate n τ z
  let D := fun t => rhs E (X t)
  have cx : Continuous X := continuous_iff_continuousAt.mpr
    (fun s => (coordinate_equation n τ z s).continuousAt)
  have hf : orbitField n τ z = synthesis E.test X := by
    funext t r
    exact primitive_model E (X t) r
  have eqe : orbitResidual n τ z = fun t r => projectionResidual E.test X D t r -
      Complex.I*(orbitPotential n τ z t r:ℂ)*synthesis E.test X t r := by
    unfold orbitResidual
    rw [hf]
  rw [hf,eqe]
  exact field_and_flux_continuous E.smooth cx ((smooth_rhs E).continuous.comp cx) (orbitPotential n τ z)

/-- Arbitrary terminal width, arbitrary terminal time and nonzero exterior mass.
The time inequalities inside localClock hold on every subinterval of the
selected window and have constants independent of the rank and terminal width. -/
theorem eventually_radiative_local_clocks {l η ε : ℝ} (hl : 0<l) (hl1 : l<1) (hη : 0<η)
    (he : 0<ε) (τ : ℝ) : ∀ᶠ n : ℕ in atTop, ∃ z : Fin (count n) → ℂ,
      localClock (orbitField n τ z) (orbitResidual n τ z) massFraction τ l ∧
      |(∫r in (5:ℝ)..6, ‖orbitField n τ z τ r‖^2)-η^2|<ε := by
  let b := (3-Real.pi)*l/2
  have hb : b<0 := div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (sub_neg.mpr Real.pi_gt_three) hl) (by norm_num)
  let δ := min ε (min (-b) (√l/2))
  have dp : 0<δ := lt_min he (lt_min (neg_pos.mpr hb) (half_pos (Real.sqrt_pos.mpr hl)))
  filter_upwards [eventually_radiative_exact_mass_effective_flux hl hl1 dp hη τ] with n h
  obtain ⟨z,hm,hd,hj,hs⟩ := h
  have dneg : transverse massFraction (orbitField n τ z) τ l<0 := by
    have a := (abs_lt.mp hd).2
    have bnd : δ≤ -b := (min_le_right _ _).trans (min_le_left _ _)
    change transverse massFraction (orbitField n τ z) τ l-b<δ at a
    linarith
  have bj : δ≤√l/2 := (min_le_right _ _).trans (min_le_right _ _)
  have c := orbit_observations_continuous n τ z
  refine ⟨z,localClock_of_calibration c.1 c.2 (fun t r => (orbit_regularity_balance n τ z t r).2)
    hl hm dneg ?_ ?_,hs.trans_le (min_le_left _ _)⟩
  · linarith only [(abs_lt.mp hj).1,bj]
  · linarith only [(abs_lt.mp hj).2,bj,Real.sqrt_pos.mpr hl]

#print axioms orbit_observations_continuous
#print axioms eventually_radiative_local_clocks
end HBL.TypeIIDynamicSelection.GalerkinLocalClock
