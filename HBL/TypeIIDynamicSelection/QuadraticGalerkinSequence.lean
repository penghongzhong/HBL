import HBL.TypeIIDynamicSelection.QuadraticGalerkinHierarchy

/-! Canonical Hartree Galerkin trajectories on arbitrary increasing-resolution
terminal data. The terminal time and the level may be chosen independently for
each member of the sequence. -/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace HBL.TypeIIDynamicSelection.QuadraticGalerkinSequence
open TerminalMassRigidity QuadraticWeakLimit QuadraticGalerkinTests QuadraticGalerkinHierarchy
open QuadraticGalerkinFlow QuadraticGalerkinDefect GalerkinConsistency

def coordinate (k : ℕ) (τ : ℝ) (z : Fin (count k) → ℂ) : ℝ → (Fin (count k) → ℂ) :=
  (global_galerkin (frame k) τ z).choose

def orbit (k : ℕ) (τ : ℝ) (z : Fin (count k) → ℂ) : ℝ → RayL2 :=
  fun t => model (frame k) (coordinate k τ z t)

theorem coordinate_start (k : ℕ) (τ : ℝ) (z : Fin (count k) → ℂ) : coordinate k τ z τ=z :=
  (global_galerkin (frame k) τ z).choose_spec.1

theorem orbit_start (k : ℕ) (τ : ℝ) (z : Fin (count k) → ℂ) : orbit k τ z τ=model (frame k) z := by
  rw [orbit,coordinate_start]

theorem orbit_continuous (k : ℕ) (τ : ℝ) (z : Fin (count k) → ℂ) : Continuous (orbit k τ z) :=
  (global_galerkin (frame k) τ z).choose_spec.2.1

theorem coordinate_equation (k : ℕ) (τ : ℝ) (z : Fin (count k) → ℂ) (t : ℝ) :
    HasDerivAt (coordinate k τ z) (QuadraticGalerkinHartree.rhs (frame k) (coordinate k τ z t)) t :=
  ((global_galerkin (frame k) τ z).choose_spec.2.2 t).1

theorem coordinate_mass (k : ℕ) (τ : ℝ) (z : Fin (count k) → ℂ) (t : ℝ) :
    QuadraticGalerkinODE.mass (coordinate k τ z t)=QuadraticGalerkinODE.mass z :=
  ((global_galerkin (frame k) τ z).choose_spec.2.2 t).2.1

theorem orbit_positive (k : ℕ) (τ : ℝ) (z : Fin (count k) → ℂ) (t : ℝ) :
    ∀ᵐ r : ℝ, r≤0 → orbit k τ z t r=0 :=
  ((global_galerkin (frame k) τ z).choose_spec.2.2 t).2.2.1

theorem orbit_retained (k : ℕ) (τ : ℝ) (z : Fin (count k) → ℂ) (j : ℕ) (hj : j<k) (t : ℝ) :
    HasDerivAt (fun x => testedField (family j) (orbit k τ z x))
      (testedRHS (family j) (orbit k τ z t)) t := by
  obtain ⟨c,h⟩ := represented k ⟨j,hj⟩
  exact retained (frame k) (orbit k τ z) (family j) c h
    (((global_galerkin (frame k) τ z).choose_spec.2.2 t).2.2.2)

theorem orbit_eventually_retained {m : ℕ → ℕ} (hm : Tendsto m atTop atTop)
    (τ : ℕ → ℝ) (z : ∀ n, Fin (count (m n)) → ℂ) (j : ℕ) :
    ∀ᶠ n in atTop, ∀ t : ℝ, HasDerivAt
      (fun x => testedField (family j) (orbit (m n) (τ n) (z n) x))
      (testedRHS (family j) (orbit (m n) (τ n) (z n) t)) t := by
  filter_upwards [hm.eventually (eventually_gt_atTop j)] with n hn
  exact orbit_retained (m n) (τ n) (z n) j hn

/-- The index can be chosen diagonally to approximate an arbitrarily
concentrated terminal profile. No index-dependent rate is imposed. -/
theorem orbit_consistent {m : ℕ → ℕ} (hm : Tendsto m atTop atTop)
    (τ : ℕ → ℝ) (z : ∀ n, Fin (count (m n)) → ℂ) {t₀ T : ℝ}
    (energy : ∀ a b : ℝ, t₀<a → a<b → b<T → ∃ M : ℝ, 0≤M ∧
      ∀ᶠ n in atTop, ∀ t ∈ Icc a b, ‖orbit (m n) (τ n) (z n) t‖≤M) :
    incrementConsistent (fun n => orbit (m n) (τ n) (z n)) t₀ T := by
  apply consistent_of_trial_tests energy (fun _ _ _ _ _ =>
    Eventually.of_forall (fun n => (orbit_continuous (m n) (τ n) (z n)).continuousOn))
  intro j a b _ _ _
  filter_upwards [orbit_eventually_retained hm τ z j] with n hn
  intro u _ v _
  exact (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hn x)
    (((rhs_continuous (family_test j)).comp (orbit_continuous (m n) (τ n) (z n))).intervalIntegrable u v)).symm

#print axioms coordinate_mass
#print axioms orbit_consistent
end HBL.TypeIIDynamicSelection.QuadraticGalerkinSequence
