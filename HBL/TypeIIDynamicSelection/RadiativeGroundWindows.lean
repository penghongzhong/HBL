import HBL.TypeIIDynamicSelection.UniformLocalOrbits
import HBL.TypeIIDynamicSelection.RadiativeGroundOrbits
import HBL.TypeIIDynamicSelection.NearGroundLocalWindows

/-! A nonzero exterior shell, an incoming near-unit mass clock, and critical
energy proximity to a bubble plus fixed radiation hold on the same finite orbit. -/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace HBL.TypeIIDynamicSelection.RadiativeGroundWindows
open QuadraticBubbleCoordinate QuadraticGalerkinHierarchy QuadraticGalerkinSequence
open DynamicMassRadius GalerkinMassBalance GalerkinLocalClock LocalMassClock
open UniformLocalOrbits NearGroundLocalWindows RadiativeGroundOrbits

theorem exists_radiative_ground_windows (l τ : ℕ→ℝ) (hl : ∀ k, 0<l k)
    (shrink : Tendsto l atTop (𝓝 0)) :
    ∃ (N : ℕ→ℕ) (z : ∀ k, Fin (count (N k))→ℂ) (δ : ℕ→ℝ),
      (∀ k, k≤N k ∧ 0<δ k) ∧ Tendsto δ atTop (𝓝 0) ∧ ∀ᶠ k in atTop,
      ∃ a d B : ℝ, clockOn (orbitField (N k) (τ k) (z k)) (orbitResidual (N k) (τ k) (z k))
        massFraction (τ k) (l k) (1-δ k) (1+δ k) a d B ∧
        ∀ t∈Icc a (τ k), ‖orbit (N k) (τ k) (z k) t-(ground (inv_pos.mpr (hl k))+radiation)‖<δ k ∧
          1/2<(∫ r in (5:ℝ)..6, ‖orbitField (N k) (τ k) (z k) t r‖^2) := by
  obtain ⟨N,z,rank,near,mass,flux,tail⟩ := exists_radiative_ground_orbits l τ hl shrink
  let G := fun k => ground (inv_pos.mpr (hl k))+radiation
  obtain ⟨δ,hδ,h0,win⟩ := windows_of_convergent_calibrations massFraction l τ hl N z G near mass flux
  refine ⟨N,z,δ,fun k => ⟨rank k,hδ k⟩,h0,?_⟩
  filter_upwards [win,tail.eventually (Ioi_mem_nhds (by norm_num : (1/2:ℝ)<1))] with k hw hs
  obtain ⟨a,d,B,clock,energy⟩ := hw
  have c := orbit_observations_continuous (N k) (τ k) (z k)
  have e := ((orbit_continuous (N k) (τ k) (z k)).sub (continuous_const (y:=G k))).norm
  have p := (e.tendsto (τ k)).eventually (Iio_mem_nhds (energy (τ k) ⟨clock.1.le,le_rfl⟩))
  have s := ((shell_continuous c.1).tendsto (τ k)).eventually (Ioi_mem_nhds hs)
  exact restrict_clock_to_neighborhood ⟨a,d,B,clock⟩ (p.and s)

#print axioms exists_radiative_ground_windows
end HBL.TypeIIDynamicSelection.RadiativeGroundWindows
