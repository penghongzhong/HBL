import HBL.TypeIIDynamicSelection.NearGroundTerminalOrbits
import HBL.TypeIIDynamicSelection.GalerkinLocalClock

/-! Energy proximity and asymptotically unit speed hold throughout the same
nonempty interval for each selected finite trajectory. -/
noncomputable section
open Set Filter
open scoped Topology
namespace HBL.TypeIIDynamicSelection.NearGroundLocalWindows
open TerminalMassRigidity QuadraticBubbleCoordinate QuadraticGalerkinHierarchy QuadraticGalerkinSequence
open DynamicMassRadius GalerkinMassBalance GalerkinLocalClock LocalMassClock NearGroundTerminalOrbits

theorem windows_of_convergent_calibrations (K : ℝ) (l τ : ℕ→ℝ) (hl : ∀ k, 0<l k)
    (N : ℕ→ℕ) (z : ∀ k, Fin (count (N k))→ℂ) (G : ℕ→RayL2)
    (near : Tendsto (fun k => ‖orbit (N k) (τ k) (z k) (τ k)-G k‖) atTop (𝓝 0))
    (mass : ∀ᶠ k in atTop, massInside (orbitField (N k) (τ k) (z k)) (τ k) (l k)=K*(l k)^2 ∧
      transverse K (orbitField (N k) (τ k) (z k)) (τ k) (l k)<0)
    (velocity : Tendsto (fun k => effectiveFlux (orbitField (N k) (τ k) (z k))
      (orbitResidual (N k) (τ k) (z k)) (τ k) (l k)/
      (transverse K (orbitField (N k) (τ k) (z k)) (τ k) (l k)*√(l k))) atTop (𝓝 1)) :
    ∃ δ : ℕ→ℝ, (∀ k, 0<δ k) ∧ Tendsto δ atTop (𝓝 0) ∧ ∀ᶠ k in atTop,
      ∃ a d B : ℝ, clockOn (orbitField (N k) (τ k) (z k)) (orbitResidual (N k) (τ k) (z k))
        K (τ k) (l k) (1-δ k) (1+δ k) a d B ∧
        ∀ t∈Icc a (τ k), ‖orbit (N k) (τ k) (z k) t-G k‖<δ k := by
  let F := fun k => orbitField (N k) (τ k) (z k)
  let J := fun k => effectiveFlux (F k) (orbitResidual (N k) (τ k) (z k)) (τ k) (l k)/
    transverse K (F k) (τ k) (l k)
  let V := fun k => J k/√(l k)
  let E := fun k => ‖orbit (N k) (τ k) (z k) (τ k)-G k‖
  let η := fun k : ℕ => 1/((k:ℝ)+1)
  let δ := fun k => E k+|V k-1|+η k
  have pos k : 0<η k := by dsimp [η]; positivity
  have ev k : 0≤E k := norm_nonneg _
  have vv : Tendsto V atTop (𝓝 1) := by simpa only [V,J,div_div] using velocity
  have dv : Tendsto (fun k => |V k-1|) atTop (𝓝 0) := by
    simpa only [sub_self,abs_zero] using (vv.sub_const 1).abs
  have sm : Tendsto η atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have en : Tendsto E atTop (𝓝 0) := near
  have zero : Tendsto δ atTop (𝓝 0) := by simpa only [zero_add] using (en.add dv).add sm
  refine ⟨δ,fun k => by dsimp only [δ]; linarith only [ev k,abs_nonneg (V k-1),pos k],zero,?_⟩
  filter_upwards [mass] with k hm
  have ep : E k<δ k := by dsimp only [δ]; linarith only [abs_nonneg (V k-1),pos k]
  have ve : |V k-1|<δ k := by dsimp only [δ]; linarith only [ev k,pos k]
  have vlo : 1-δ k < V k := by linarith only [(abs_lt.mp ve).1]
  have vhi : V k < 1+δ k := by linarith only [(abs_lt.mp ve).2]
  have rootp := Real.sqrt_pos.mpr (hl k)
  have cs := orbit_observations_continuous (N k) (τ k) (z k)
  have clock : localClockBetween (F k) (orbitResidual (N k) (τ k) (z k)) K (τ k) (l k)
      (1-δ k) (1+δ k) :=
    localClockBetween_of_calibration cs.1 cs.2 (fun t r => (orbit_regularity_balance (N k) (τ k) (z k) t r).2)
      (hl k) hm.1 hm.2 ((lt_div_iff₀ rootp).mp vlo) ((div_lt_iff₀ rootp).mp vhi)
  have ce : Continuous (fun t => ‖orbit (N k) (τ k) (z k) t-G k‖) :=
    ((orbit_continuous (N k) (τ k) (z k)).sub continuous_const).norm
  exact restrict_clock_to_neighborhood clock ((ce.tendsto (τ k)).eventually (Iio_mem_nhds ep))

theorem exists_near_ground_windows (l τ : ℕ→ℝ) (hl : ∀ k, 0<l k)
    (shrink : Tendsto l atTop (𝓝 0)) :
    ∃ (N : ℕ→ℕ) (z : ∀ k, Fin (count (N k))→ℂ) (δ : ℕ→ℝ),
      (∀ k, k≤N k ∧ 0<δ k) ∧ Tendsto δ atTop (𝓝 0) ∧ ∀ᶠ k in atTop,
      ∃ a d B : ℝ, clockOn (orbitField (N k) (τ k) (z k)) (orbitResidual (N k) (τ k) (z k))
        massFraction (τ k) (l k) (1-δ k) (1+δ k) a d B ∧
        ∀ t∈Icc a (τ k), ‖orbit (N k) (τ k) (z k) t-ground (inv_pos.mpr (hl k))‖<δ k := by
  obtain ⟨N,z,hN,close,hm,hv⟩ := exists_near_ground_terminal_orbits l τ hl shrink
  obtain ⟨δ,hδ,h0,hw⟩ := windows_of_convergent_calibrations massFraction l τ hl N z
    (fun k => ground (inv_pos.mpr (hl k))) close hm hv
  exact ⟨N,z,δ,fun k => ⟨hN k,hδ k⟩,h0,hw⟩

#print axioms windows_of_convergent_calibrations
#print axioms exists_near_ground_windows
end HBL.TypeIIDynamicSelection.NearGroundLocalWindows
