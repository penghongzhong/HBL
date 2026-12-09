import HBL.TypeIIDynamicSelection.FirstMassRadius
import HBL.TypeIIDynamicSelection.HartreeMeasuredBlowup

/-! The finite-dimensional inputs contain no prescribed time-dependent width.
The radius is the first crossing of a spatially measured mass level. Its
continuity, differentiability and terminal decay are conclusions. -/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace HBL.TypeIIDynamicSelection.HartreeFirstMassBlowup
open TerminalMassRigidity QuadraticTypeII QuadraticGalerkinHierarchy GalerkinDataBlowup
open GalerkinRadialDifferences GalerkinFluxBlowup GalerkinFluxCriterion GalerkinMassBalance
open DynamicMassRadius GalerkinMassBlowup HartreeMeasuredBlowup FirstMassRadius

def excess {m : ℕ → ℕ} {τ : ℕ → ℝ} (z : (n : ℕ) → Fin (count (m n)) → ℂ)
    (K : ℝ) (n : ℕ) (t r : ℝ) := massInside (physicalField m τ z n) t r - K*r^2

def firstMassRadius {m : ℕ → ℕ} {τ : ℕ → ℝ} (z : (n : ℕ) → Fin (count (m n)) → ℂ)
    (K : ℝ) (d B : ℕ → ℝ) (n : ℕ) := firstRoot (excess (τ:=τ) z K n) (d n) (B n)

/-- Pointwise tests on the genuine coefficient flow, with rank-dependent
spatial brackets. The terminal witness only has to reach the mass level. -/
structure LevelTests {m : ℕ → ℕ} {τ : ℕ → ℝ} (z : (n : ℕ) → Fin (count (m n)) → ℂ)
    (d B seed : ℕ → ℝ) (a K c C : ℝ) : Prop where
  horizon : ∀ n, a≤τ n
  inner_pos : ∀ n, 0<d n
  left : ∀ n t, t∈Icc a (τ n) → excess (τ:=τ) z K n t (d n)<0
  positive : ∀ n t, t∈Icc a (τ n) → ∃ r∈Icc (d n) (B n), 0<excess (τ:=τ) z K n t r
  crosses : ∀ n t, t∈Icc a (τ n) →
    transverse K (physicalField m τ z n) t (firstMassRadius (τ:=τ) z K d B n t)≠0
  flux : ∀ n t, t∈Ioo a (τ n) →
    let r := firstMassRadius (τ:=τ) z K d B n t
    let J := effectiveFlux (physicalField m τ z n) (orbitResidual (m n) (τ n) (z n)) t r /
      transverse K (physicalField m τ z n) t r
    c*Real.sqrt r ≤ J ∧ J ≤ C*Real.sqrt r
  seed_mem : ∀ n, seed n ∈ Icc (d n) (B n)
  seed_level : ∀ n, 0≤excess (τ:=τ) z K n (τ n) (seed n)
  seed_limit : Tendsto seed atTop (𝓝 0)

theorem tracking_at_first_mass_level {m : ℕ → ℕ} {τ d B seed : ℕ → ℝ}
    {z : (n : ℕ) → Fin (count (m n)) → ℂ} {a K c C : ℝ}
    (data : LevelTests (τ:=τ) z d B seed a K c C) :
    let ρ := firstMassRadius (τ:=τ) z K d B
    Tendsto (fun n => Real.sqrt (ρ n (τ n))) atTop (𝓝 0) ∧
    FluxTracking (physicalField m τ z) (fun n => orbitResidual (m n) (τ n) (z n)) ρ τ K a c C := by
  let ρ := firstMassRadius (τ:=τ) z K d B
  have joint (n : ℕ) : Continuous (fun p : ℝ×ℝ => excess (τ:=τ) z K n p.1 p.2) := by
    have hm : Differentiable ℝ (fun p : ℝ×ℝ => massInside (physicalField m τ z n) p.1 p.2) :=
      fun p => (orbit_regularity_balance (m n) (τ n) (z n) p.1 p.2).2.1
    exact hm.continuous.sub (continuous_const.mul (continuous_snd.pow 2))
  have spec (n : ℕ) (t : ℝ) (ht : t∈Icc a (τ n)) : ρ n t∈Ioc (d n) (B n) ∧
      excess (τ:=τ) z K n t (ρ n t)=0 ∧
      ∀ r∈Icc (d n) (B n), 0≤excess (τ:=τ) z K n t r → ρ n t≤r := by
    exact firstRoot_spec (H:=excess (τ:=τ) z K n) (t:=t) ((joint n).comp (continuous_const.prodMk continuous_id))
      (data.left n t ht) (data.positive n t ht)
  have continuous (n : ℕ) : ContinuousOn (ρ n) (Icc a (τ n)) := by
    apply continuousOn_firstRoot (H:=excess (τ:=τ) z K n) (joint n) (data.left n) (data.positive n)
    intro t ht
    let r := ρ n t
    have F := (orbit_regularity_balance (m n) (τ n) (z n) t r).1
    have derivM := radial_mass_derivative (t:=t) (R:=r) (F:=physicalField m τ z n) F
    have hD : HasDerivAt (excess (τ:=τ) z K n t) (-transverse K (physicalField m τ z n) t r) r := by
      apply (derivM.sub (((hasDerivAt_id r).pow 2).const_mul K)).congr_deriv
      unfold transverse
      dsimp
      ring
    apply deriv_pos_at_firstRoot (H:=excess (τ:=τ) z K n) (t:=t) ((joint n).comp (continuous_const.prodMk continuous_id))
      (data.left n t ht) (data.positive n t ht)
    change deriv (excess (τ:=τ) z K n t) r ≠ 0
    rw [hD.deriv]
    exact neg_ne_zero.mpr (data.crosses n t ht)
  have terminal : Tendsto (fun n => Real.sqrt (ρ n (τ n))) atTop (𝓝 0) := by
    apply squeeze_zero (fun _ => Real.sqrt_nonneg _) (fun n => Real.sqrt_le_sqrt
      ((spec n (τ n) ⟨data.horizon n,le_rfl⟩).2.2 (seed n) (data.seed_mem n) (data.seed_level n)))
    simpa using data.seed_limit.sqrt
  refine ⟨terminal,tracking_of_galerkin_flux z continuous (fun n t ht =>
    (data.inner_pos n).trans (spec n t ⟨ht.1.le,ht.2.le⟩).1.1) ?_ ?_ (data.flux)⟩
  · intro n t ht
    exact sub_eq_zero.mp (spec n t ⟨ht.1.le,ht.2.le⟩).2.1
  · intro n t ht
    exact data.crosses n t ⟨ht.1.le,ht.2.le⟩

/-- Strong original Hartree blowup with a two-sided quadratic physical mass
radius, from spatial crossing and current tests on the finite Galerkin flows. -/
theorem exists_mass_rate_of_first_crossings {m : ℕ → ℕ} {τ d B seed : ℕ → ℝ}
    (z : (n : ℕ) → Fin (count (m n)) → ℂ) {a T K c C M : ℝ}
    (hm : Tendsto m atTop atTop) (hτ : Tendsto τ atTop (𝓝 T)) (ha : a<T)
    (hK : 0<K) (hc : 0<c) (hcC : c≤C) (data : LevelTests (τ:=τ) z d B seed a K c C)
    (hM : 0≤M) (energy : ∀ n t, t∈Ioo a (τ n) → ‖fields m τ z n t‖≤M)
    (samples : sampledBound (fields m τ z) a T) :
    massConcentrationSolution a T K ((c/2)^2) ((2*C)^2) := by
  obtain ⟨limit,track⟩ := tracking_at_first_mass_level data
  exact mass_rate_from_tracking z hm hτ ha hK hc hcC limit track hM energy samples

/-- At a level above 1/8 the same singular strong solution exhibits both
rates at directly detected points. -/
theorem exists_measured_blowup_of_first_crossings {m : ℕ → ℕ} {τ d B seed : ℕ → ℝ}
    (z : (n : ℕ) → Fin (count (m n)) → ℂ) {a T K c C M : ℝ}
    (hm : Tendsto m atTop atTop) (hτ : Tendsto τ atTop (𝓝 T)) (ha : a<T)
    (hK : 1/8<K) (hc : 0<c) (hcC : c≤C) (data : LevelTests (τ:=τ) z d B seed a K c C)
    (hM : 0≤M) (energy : ∀ n t, t∈Ioo a (τ n) → ‖fields m τ z n t‖≤M)
    (samples : sampledBound (fields m τ z) a T) : measuredBlowup a T :=
  measured_of_mass_solution hK (sq_pos_of_pos (half_pos hc)) (sq_pos_of_pos (by linarith : 0<2*C))
    (exists_mass_rate_of_first_crossings z hm hτ ha (by linarith) hc hcC data hM energy samples)

/-- Every positive normalized mass level yields a positive normalized probe
threshold and the two-sided amplitude rate. -/
theorem exists_radius_and_amplitude_of_first_crossings {m : ℕ → ℕ} {τ d B seed : ℕ → ℝ}
    (z : (n : ℕ) → Fin (count (m n)) → ℂ) {a T K c C M : ℝ}
    (hm : Tendsto m atTop atTop) (hτ : Tendsto τ atTop (𝓝 T)) (ha : a<T)
    (hK : 0<K) (hc : 0<c) (hcC : c≤C) (data : LevelTests (τ:=τ) z d B seed a K c C)
    (hM : 0≤M) (energy : ∀ n t, t∈Ioo a (τ n) → ‖fields m τ z n t‖≤M)
    (samples : sampledBound (fields m τ z) a T) : measuredBlowupAt (Real.sqrt K) a T :=
  measured_of_mass_solution_at (Real.sqrt_pos.mpr hK) (by rw [Real.sq_sqrt hK.le]; linarith) (sq_pos_of_pos (half_pos hc)) (sq_pos_of_pos (by linarith : 0<2*C))
    (exists_mass_rate_of_first_crossings z hm hτ ha hK hc hcC data hM energy samples)

/-- The distributional solution and its mass-radius rate require only uniform
energy control in addition to the spatial level tests. -/
theorem exists_weak_mass_rate_of_first_crossings {m : ℕ → ℕ} {τ d B seed : ℕ → ℝ}
    (z : (n : ℕ) → Fin (count (m n)) → ℂ) {a T K c C M : ℝ}
    (hm : Tendsto m atTop atTop) (hτ : Tendsto τ atTop (𝓝 T)) (ha : a<T)
    (hK : 0<K) (hc : 0<c) (hcC : c≤C) (data : LevelTests (τ:=τ) z d B seed a K c C)
    (hM : 0≤M) (energy : ∀ n t, t∈Ioo a (τ n) → ‖fields m τ z n t‖≤M)
    : weakMassConcentrationSolution a T K ((c/2)^2) ((2*C)^2) := by
  obtain ⟨limit,track⟩ := tracking_at_first_mass_level data
  exact weak_mass_rate_of_galerkin_flux z hm hτ ha hK hc hcC limit track.cont track.pos
    track.level track.transverse_ne track.flux hM energy

#print axioms exists_weak_mass_rate_of_first_crossings
#print axioms tracking_at_first_mass_level
#print axioms exists_radius_and_amplitude_of_first_crossings
#print axioms exists_mass_rate_of_first_crossings
#print axioms exists_measured_blowup_of_first_crossings
end HBL.TypeIIDynamicSelection.HartreeFirstMassBlowup
