import HBL.TypeIIDynamicSelection.GalerkinLocalClock
import HBL.TypeIIDynamicSelection.UniformTerminalOrbits

/-! Unconditional sequences of bounded-energy true finite trajectories with
observable clocks. The energy, shell and current bounds hold throughout the
same interval; its starting time can still depend on the stage. -/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace HBL.TypeIIDynamicSelection.UniformLocalOrbits
open QuadraticGalerkinHierarchy QuadraticGalerkinSequence GalerkinMassBalance
  DynamicMassRadius LocalMassClock GalerkinLocalClock UniformTerminalOrbits

def shell (F : ℝ → ℝ → ℂ) (t : ℝ) : ℝ := ∫ r in (5:ℝ)..6, ‖F t r‖^2

theorem shell_continuous {F : ℝ→ℝ→ℂ} (h : Continuous (fun p : ℝ×ℝ => F p.1 p.2)) :
    Continuous (shell F) := by
  apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (f:=fun t r => ‖F t r‖^2)
  have e : Function.uncurry (fun t r : ℝ => ‖F t r‖^2)=(fun p : ℝ×ℝ => ‖F p.1 p.2‖)^2 := by
    funext p
    exact (Pi.pow_apply _ _ _).symm
  rw [e]
  exact h.norm.pow 2

/-- One norm bound and two speed constants work for all terminal widths. -/
theorem exists_uniform_orbit_windows :
    ∃ M : ℝ, ∀ {l ε : ℝ}, 0<l → l<1 → 0<ε → ∀ τ : ℝ, ∀ᶠ n : ℕ in atTop,
      ∃ (z : Fin (count n) → ℂ) (a d B : ℝ),
        clockOn (orbitField n τ z) (orbitResidual n τ z) 1 τ l (1/4) 4 a d B ∧
        ∀ t∈Icc a τ, ‖orbit n τ z t‖<M ∧ |shell (orbitField n τ z) t-1|<ε := by
  obtain ⟨M,hM⟩ := exists_uniform_terminal_orbits
  refine ⟨M,?_⟩
  intro l ε hl hl₁ he τ
  filter_upwards [hM hl hl₁ he τ] with n h
  obtain ⟨z,hm,hd,hL,hU,hs,hn⟩ := h
  have c := orbit_observations_continuous n τ z
  have hc : localClockBetween (orbitField n τ z) (orbitResidual n τ z) 1 τ l (1/4) 4 := by
    apply localClockBetween_of_calibration c.1 c.2 (fun t r => (orbit_regularity_balance n τ z t r).2) hl hm hd
    · linarith only [hL,Real.sqrt_pos.mpr hl]
    · linarith only [hU,Real.sqrt_pos.mpr hl]
  have cenergy := (orbit_continuous n τ z).norm
  have cshell : Continuous (fun t : ℝ => |shell (orbitField n τ z) t-1|) :=
    ((shell_continuous c.1).sub (continuous_const (y:=(1:ℝ)))).abs
  have near : ∀ᶠ t in 𝓝 τ, ‖orbit n τ z t‖<M ∧ |shell (orbitField n τ z) t-1|<ε :=
    ((cenergy.tendsto τ).eventually (Iio_mem_nhds hn)).and ((cshell.tendsto τ).eventually (Iio_mem_nhds hs))
  obtain ⟨a,d,B,clock,est⟩ := restrict_clock_to_neighborhood hc near
  exact ⟨z,a,d,B,clock,est⟩

/-- For arbitrary terminal times and shrinking positive widths one can choose
one strictly increasing sequence of dimensions and a single orbit per stage. -/
theorem diagonal_uniform_orbit_windows (τ l ε : ℕ → ℝ)
    (hl : ∀ j, 0<l j) (hl₁ : ∀ j, l j<1) (he : ∀ j, 0<ε j) :
    ∃ (M : ℝ) (m : ℕ→ℕ) (z : (j : ℕ) → Fin (count (m j)) → ℂ) (a d B : ℕ → ℝ),
      StrictMono m ∧ ∀ j,
        clockOn (orbitField (m j) (τ j) (z j)) (orbitResidual (m j) (τ j) (z j))
          1 (τ j) (l j) (1/4) 4 (a j) (d j) (B j) ∧
        ∀ t∈Icc (a j) (τ j), ‖orbit (m j) (τ j) (z j) t‖<M ∧
          |shell (orbitField (m j) (τ j) (z j)) t-1|<ε j := by
  obtain ⟨M,each⟩ := exists_uniform_orbit_windows
  choose N done using (fun j => Filter.eventually_atTop.mp (each (hl j) (hl₁ j) (he j) (τ j)))
  let m : ℕ → ℕ := Nat.rec (motive:=fun _ => ℕ) (N 0) (fun i prev => max (prev+1) (N (i+1)))
  have grows : StrictMono m := strictMono_nat_of_lt_succ (fun i => (Nat.lt_succ_self (m i)).trans_le (le_max_left _ _))
  have above (j : ℕ) : N j ≤ m j := by
    cases j with
    | zero => exact le_rfl
    | succ i => exact le_max_right _ _
  choose z a d B facts using fun j => done j (m j) (above j)
  exact ⟨M,m,z,a,d,B,grows,facts⟩

#print axioms shell_continuous
#print axioms exists_uniform_orbit_windows
#print axioms diagonal_uniform_orbit_windows
end HBL.TypeIIDynamicSelection.UniformLocalOrbits
