import HBL.TypeIIDynamicSelection.StationaryGalerkinSlab
import HBL.TypeIIDynamicSelection.GalerkinRestart

/-! Restarting the exact finite flow iterates the rank-uniform stationary estimate
to every prescribed bounded physical time interval. -/
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology
namespace HBL.TypeIIDynamicSelection.StationaryGalerkinHorizons
open TerminalMassRigidity QuadraticGalerkinHierarchy QuadraticGalerkinSequence
open QuadraticGalerkinFlow QuadraticGalerkinHartree QuadraticGalerkinODE QuadraticGalerkinGroundCutoff
open GroundRelativeEnergy StationaryGalerkinSlab

theorem stable_on_compact_time (L δ : ℝ) (hδ : 0<δ) :
    ∃ ξ : ℝ, 0<ξ ∧ ∀ (k : ℕ) (T : ℝ) (z : Fin (count k)→ℂ), ‖model (frame k) z-W‖<ξ →
      ∀ t∈Icc (T-L) T, ‖orbit k T z t-W‖<δ := by
  exact on_compact_of_slab W uniform_stationary_slab L δ hδ

/-- Lengths and target errors may vary independently. A single actual
orbit at each stage shadows the stationary continuum bubble over that whole length. -/
theorem exists_growing_horizons (L ε T : ℕ→ℝ) (he : ∀ n, 0<ε n) :
    ∃ (N : ℕ→ℕ) (z : ∀ n, Fin (count (N n))→ℂ), (∀ n, n≤N n) ∧
      ∀ n, ∀ t∈Icc (T n-L n) (T n), ‖orbit (N n) (T n) (z n) t-W‖<ε n := by
  have row (n : ℕ) : ∃ (k : ℕ) (z : Fin (count k)→ℂ), n≤k ∧
      ∀ t∈Icc (T n-L n) (T n), ‖orbit k (T n) z t-W‖<ε n := by
    obtain ⟨ξ,hξ,st⟩ := stable_on_compact_time (L n) (ε n) (he n)
    obtain ⟨k,hk,z,hz⟩ := ((eventually_ge_atTop n).and
      (eventually_approximate_ground (l:=1) zero_lt_one hξ)).exists
    exact ⟨k,z,hk,st k (T n) z hz⟩
  choose N z hN hz using row
  exact ⟨N,z,hN,hz⟩

#print axioms stable_on_compact_time
#print axioms exists_growing_horizons
end HBL.TypeIIDynamicSelection.StationaryGalerkinHorizons
