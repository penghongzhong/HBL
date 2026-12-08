import HBL.TypeIIDynamicSelection.GalerkinRadiativeData

/-! Convergence of terminal data in both physical mass and the critical
energy coordinate for a shrinking bubble and fixed nonzero radiation. -/
noncomputable section
open Filter Set MeasureTheory
open scoped Topology BigOperators
namespace HBL.TypeIIDynamicSelection.GalerkinRadiationLimit
open TerminalMassRigidity QuadraticTypeII QuadraticBubbleCoordinate QuadraticGalerkinTests
open QuadraticGalerkinHartree QuadraticGalerkinHierarchy QuadraticGalerkinFlow QuadraticGalerkinSequence
open QuadraticGalerkinPhysicalMass QuadraticGalerkinEnergyDensity GalerkinRadiativeData
open QuadraticGalerkinODE (mass)

private theorem primitive_joined {ι : Type*} [Fintype ι] (E : Frame ι) (x y : ι → ℝ) (δ r : ℝ) :
    massField E (joined x y δ) r = massField E (fun i => (x i:ℂ)) r +
      (Complex.I*(δ:ℂ))*massField E (fun i => (y i:ℂ)) r := by
  simp only [massField,joined,add_mul,Finset.sum_add_distrib,Finset.mul_sum,mul_assoc]

/-- Simultaneous convergence of the energy error, of the terminal primitive
in physical mass, and of mass at arbitrary observation times. -/
def terminalBehavior (d : ℝ → ℝ) (τ : ℕ → ℝ) (hp : ∀ n, 0<d (τ n))
    (j : ℕ) (δ : ℝ) (m : ℕ → ℕ) : Prop :=
    ∃ z : (n : ℕ) → Fin (count (m n)) → ℂ,
      Tendsto (fun n => ‖orbit (m n) (τ n) (z n) (τ n)-
        (ground (inv_pos.mpr (hp n))+radiation j δ)‖) atTop (𝓝 0) ∧
      Tendsto (fun n => ∫ r, ‖energyPrimitive (orbit (m n) (τ n) (z n) (τ n)) r -
        (Complex.I*(δ:ℂ))*(family j r:ℂ)‖^2) atTop (𝓝 0) ∧
      (∀ s : ℕ → ℝ, Tendsto (fun n => ∫ r, ‖energyPrimitive (orbit (m n) (τ n) (z n) (s n)) r‖^2)
        atTop (𝓝 (δ^2*(∫ r, (family j r)^2)))) ∧
      ∀ n, ∀ᶠ t in 𝓝 (τ n), 1/2≤probe (energyPrimitive (orbit (m n) (τ n) (z n) t)) (d t) ∧
        ∀ r : ℝ, 0<r → (r<(1/16)*d t ∨ 16*d t<r) →
          probe (energyPrimitive (orbit (m n) (τ n) (z n) t)) r≤3/8

/-- The resolution may depend on the core data. The mass conclusion holds at
arbitrarily chosen, possibly moving, observation times. -/
theorem join_vanishing_cores {d : ℝ → ℝ} (hd : Continuous d) (τ : ℕ → ℝ)
    (hp : ∀ n, 0<d (τ n)) (j : ℕ) (δ : ℝ) (small : ‖radiation j δ‖<1/512)
    {m : ℕ → ℕ} (hj : ∀ n, j<m n) (x : (n : ℕ) → Fin (count (m n)) → ℝ)
    (he : ∀ n, ‖model (frame (m n)) (fun i => (x n i:ℂ))-ground (inv_pos.mpr (hp n))‖<1/512)
    (henergy : Tendsto (fun n => ‖model (frame (m n)) (fun i => (x n i:ℂ))-
      ground (inv_pos.mpr (hp n))‖) atTop (𝓝 0))
    (hmass : Tendsto (fun n => mass (fun i => (x n i:ℂ))) atTop (𝓝 0)) :
    terminalBehavior d τ hp j δ m := by
  choose y hprim hmod hm using fun n => represented_mass_ray_real j (m n) (hj n)
  let z := fun n => joined (x n) (y n) δ
  have start (n : ℕ) : orbit (m n) (τ n) (z n) (τ n)=
      model (frame (m n)) (fun i => (x n i:ℂ))+radiation j δ := by
    rw [orbit_start,show z n=joined _ _ _ from rfl,joined_model,hmod,radiation]
  refine ⟨z,?_,?_,?_,?_⟩
  · simpa only [start,add_sub_add_right_eq_sub] using henergy
  · have eq (n : ℕ) (r : ℝ) : energyPrimitive (orbit (m n) (τ n) (z n) (τ n)) r -
        (Complex.I*(δ:ℂ))*(family j r:ℂ)=massField (frame (m n)) (fun i => (x n i:ℂ)) r := by
      rw [orbit_start,primitive_model,show z n=joined _ _ _ from rfl,primitive_joined,hprim,add_sub_cancel_right]
    simpa only [eq,physical_mass] using hmass
  · intro s
    have lim := hmass.add (tendsto_const_nhds (x:=(δ^2*(∫ r, (family j r)^2))))
    simpa only [orbit_physical_mass,z,joined_mass,hm,zero_add] using lim
  · intro n
    apply detect_near_endpoint (orbit_continuous _ _ _) hd (hp n)
    rw [start,add_sub_right_comm]
    exact (norm_add_le _ _).trans_lt (by linarith [he n])

#print axioms join_vanishing_cores
end HBL.TypeIIDynamicSelection.GalerkinRadiationLimit
