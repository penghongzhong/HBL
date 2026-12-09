import HBL.TypeIIDynamicSelection.GalerkinCommonHorizon
import HBL.TypeIIDynamicSelection.UniformLocalOrbits

/-! Strict positivity of all the finite-rank optimization problems with
one energy constant, constructed at every endpoint from actual orbits. -/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace HBL.TypeIIDynamicSelection.GalerkinCommonHorizon
open QuadraticGalerkinHierarchy QuadraticGalerkinSequence GalerkinMassBalance
open LocalMassClock UniformLocalOrbits

/-- The energy bound is independent of the rank cutoff, terminal scale,
and prescribed terminal time. The positive witness duration may depend on them. -/
theorem exists_uniform_positive_finite_horizons :
    ∃ M : ℝ, ∀ T : ℝ, ∀ k : ℕ, 0<horizon T M k := by
  obtain ⟨M,windows⟩ := exists_uniform_orbit_windows
  refine ⟨M,?_⟩
  intro T k
  let l := 1/((k:ℝ)+2)
  have hl : 0<l := by dsimp [l]; positivity
  have hl₁ : l<1 := by
    dsimp [l]
    exact (div_lt_one (by positivity)).mpr (by linarith only [Nat.cast_nonneg (α:=ℝ) k])
  have hcap : l≤1/((k:ℝ)+1) := one_div_le_one_div_of_le (by positivity) (by linarith)
  have near := windows hl hl₁ (show (0:ℝ)<1/4 by norm_num) T
  obtain ⟨n,zwin,hn⟩ := (near.and (eventually_ge_atTop k)).exists
  obtain ⟨z,a,d,B,clock,bd⟩ := zwin
  have ha := clock.1
  have tail := (bd T ⟨ha.le,le_rfl⟩).2
  have w : Witness T M k (T-a) := by
    refine ⟨n,hn,l,hl,hcap,z,d,B,?_⟩
    rw [show T-(T-a)=a by ring]
    refine ⟨clock,fun t ht => (bd t ht).1.le,?_⟩
    change 1/2≤shell (orbitField n T z) T
    linarith only [(abs_lt.mp tail).1]
  exact horizon_pos_of_witness (sub_pos.mpr ha) w

#print axioms exists_uniform_positive_finite_horizons
end HBL.TypeIIDynamicSelection.GalerkinCommonHorizon
