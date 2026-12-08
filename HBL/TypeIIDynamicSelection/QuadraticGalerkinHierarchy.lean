import HBL.TypeIIDynamicSelection.QuadraticGalerkinBasis
import HBL.TypeIIDynamicSelection.QuadraticGalerkinDefect
import HBL.TypeIIDynamicSelection.QuadraticGalerkinFlow
import HBL.TypeIIDynamicSelection.GalerkinConsistency

/-! The actual finite-dimensional Hartree equations have a global orbit
for arbitrary coefficients at every level of one fixed test hierarchy.
A local uniform energy estimate alone suffices for distributional consistency. -/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology InnerProductSpace ContDiff BigOperators
namespace HBL.TypeIIDynamicSelection.QuadraticGalerkinHierarchy
open TerminalMassRigidity QuadraticWeakLimit QuadraticGalerkinTests QuadraticGalerkinBasis
open QuadraticGalerkinHartree QuadraticGalerkinDefect QuadraticGalerkinFlow GalerkinConsistency

def count (n : ℕ) := (finite_test_frame n).choose
def frame (n : ℕ) : Frame (Fin (count n)) := (finite_test_frame n).choose_spec.choose
theorem represented (n : ℕ) (j : Fin n) : ∃ c : Fin (count n) → ℝ,
    ∀ r : ℝ, family j.val r = ∑ i, c i*(frame n).test i r :=
  (finite_test_frame n).choose_spec.choose_spec j

theorem retained {ι : Type*} [Fintype ι] (E : Frame ι)
    (q : ℝ → RayL2) (φ : ℝ → ℝ) (c : ι → ℝ)
    (eq : ∀ r, φ r=∑ i, c i*E.test i r) {t : ℝ}
    (law : ∀ i, HasDerivAt (fun t => testedField (E.test i) (q t)) (testedRHS (E.test i) (q t)) t) :
    HasDerivAt (fun t => testedField φ (q t)) (testedRHS φ (q t)) t := by
  have eq' := funext eq
  have lin (s : ℝ) := tested_combination c E.test (fun i => ⟨E.smooth i,E.compact i,E.positive i⟩) (q s)
  rw [←eq'] at lin
  have jt := HasDerivAt.fun_sum (u:=Finset.univ) (fun i _ => (law i).const_mul (c i:ℂ))
  apply (jt.congr_of_eventuallyEq (Eventually.of_forall fun s => (lin s).1)).congr_deriv
  exact (lin t).2.symm

/-- No evolution, Galerkin consistency estimate or finite-test relation is
an input. Every time and every vector of starting coefficients is allowed. -/
theorem realized_hierarchy (τ : ℕ → ℝ) (z : (n : ℕ) → Fin (count n) → ℂ) :
    ∃ Q : ℕ → ℝ → RayL2,
      (∀ n, Q n (τ n)=model (frame n) (z n)) ∧
      (∀ n, Continuous (Q n)) ∧ (∀ n t, ∀ᵐ r : ℝ, r≤0 → Q n t r=0) ∧
      (∀ j n : ℕ, j<n → ∀ t : ℝ, HasDerivAt (fun x => testedField (family j) (Q n x))
        (testedRHS (family j) (Q n t)) t) ∧
      ∀ t₀ T : ℝ, (∀ a b : ℝ, t₀<a → a<b → b<T → ∃ M : ℝ, 0≤M ∧
        ∀ᶠ n in atTop, ∀ t ∈ Icc a b, ‖Q n t‖≤M) → incrementConsistent Q t₀ T := by
  classical
  choose X start cont law using (fun n => global_galerkin (frame n) (τ n) (z n))
  let Q := fun n t => model (frame n) (X n t)
  have exactLaw (j n : ℕ) (hj : j<n) (t : ℝ) :
      HasDerivAt (fun x => testedField (family j) (Q n x)) (testedRHS (family j) (Q n t)) t := by
    obtain ⟨c,h⟩ := represented n ⟨j,hj⟩
    exact retained (frame n) (Q n) (family j) c h (law n t).2.2.2
  refine ⟨Q,fun n => by simp only [Q,start],cont,fun n t => (law n t).2.2.1,exactLaw,?_⟩
  intro t₀ T energy
  apply consistent_of_trial_tests energy (fun _ _ _ _ _ => Eventually.of_forall (fun n => (cont n).continuousOn))
  intro j a b _ _ _
  filter_upwards [eventually_gt_atTop j] with n hn
  intro u _ v _
  exact (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => exactLaw j n hn x)
    (((rhs_continuous (family_test j)).comp (cont n)).intervalIntegrable u v)).symm

#print axioms realized_hierarchy
end HBL.TypeIIDynamicSelection.QuadraticGalerkinHierarchy
