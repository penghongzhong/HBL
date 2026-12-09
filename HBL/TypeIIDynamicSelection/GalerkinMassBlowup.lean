import HBL.TypeIIDynamicSelection.GalerkinFluxCriterion
import HBL.TypeIIDynamicSelection.MassRadiusLimit

/-! An intrinsic ball-mass concentration scale for a strong radial solution
of the original Hartree equation. The initial criterion involves neither a
prescribed asymptotic profile nor a spatial tail condition. -/
noncomputable section
open Filter Set
open scoped Topology InnerProductSpace
namespace HBL.TypeIIDynamicSelection.GalerkinMassBlowup
open TerminalMassRigidity QuadraticTypeII QuadraticGalerkinHierarchy GalerkinDataBlowup
open GalerkinConsistency GalerkinRadialDifferences GalerkinFluxBlowup GalerkinFluxCriterion
open GalerkinMassBalance DynamicMassRadius MassRadiusLimit

/-- A single positive-mass trajectory and a choice of physical mass radii
on the whole open interval, with explicit two-sided comparison constants. -/
def massConcentrationSolution (a T K L U : ℝ) : Prop :=
  ∃ Q : ℝ → RayL2, ∃ R : ℝ → ℝ,
    (∀ t ∈ Ioo a T, PositiveRay (Q t)) ∧ ContinuousOn Q (Ioo a T) ∧
    satisfiesHartree Q a T ∧ localStrichartz Q a T ∧
    (∃ M : ℝ, ∀ t ∈ Ioo a T, ‖Q t‖≤M) ∧
    (∀ z : RayL2, ¬ Tendsto Q (𝓝[<] T) (𝓝 z)) ∧
    ∀ t ∈ Ioo a T, R t ∈ Icc (L*(T-t)^2) (U*(T-t)^2) ∧
      ballMass (Q t) (R t)=K*(R t)^2

/-- The weak and strong compactness criteria share the same mass extraction,
including the obstruction to a strong terminal energy trace. -/
private theorem mass_clock_of_weak_slices {m : ℕ → ℕ} {τ : ℕ → ℝ}
    (z : (n : ℕ) → Fin (count (m n)) → ℂ) {ρ : ℕ → ℝ → ℝ} {e : ℕ → ℝ → ℝ → ℂ}
    {t₀ T K c C : ℝ} {k : ℕ → ℕ} {Q : ℝ → RayL2} (hk : StrictMono k)
    (hτ : Tendsto τ atTop (𝓝 T)) (ht : t₀<T) (hK : 0<K) (hc : 0<c) (hcC : c≤C)
    (hzero : Tendsto (fun n => Real.sqrt (ρ n (τ n))) atTop (𝓝 0))
    (track : FluxTracking (physicalField m τ z) e ρ τ K t₀ c C)
    (weak : ∀ t ∈ Ioo t₀ T, WeakTo (fun n => fields m τ z (k n) t) (Q t)) :
    ∃ R : ℝ → ℝ, (∀ z : RayL2, ¬ Tendsto Q (𝓝[<] T) (𝓝 z)) ∧
      ∀ t ∈ Ioo t₀ T, R t ∈ Icc ((c/2)^2*(T-t)^2) ((2*C)^2*(T-t)^2) ∧
        ballMass (Q t) (R t)=K*(R t)^2 := by
  classical
  let L := (c/2)^2
  let U := (2*C)^2
  have hL : 0<L := by dsimp [L]; positivity
  have radii (t : ℝ) (hi : t ∈ Ioo t₀ T) :
      ∃ r ∈ Icc (L*(T-t)^2) (U*(T-t)^2), ballMass (Q t) r = K*r^2 := by
    have hwindow := hk.tendsto_atTop.eventually (finite_width_window track hτ hzero hc (hc.trans_le hcC) hi)
    apply mass_level_of_weak (weak t hi) (mul_pos hL (sq_pos_of_pos (sub_pos.mpr hi.2))) hwindow
    filter_upwards [(hτ.comp hk.tendsto_atTop).eventually (Ioi_mem_nhds hi.2)] with n hn
    exact track.level _ _ ⟨hi.1,hn⟩
  let R (t:ℝ) := if hi:t∈Ioo t₀ T then (radii t hi).choose else 0
  have tracked (t:ℝ) (h:t∈Ioo t₀ T) :
      R t ∈ Icc (L*(T-t)^2) (U*(T-t)^2) ∧ ballMass (Q t) (R t)=K*(R t)^2 := by
    simpa only [R,dite_eq_left h] using (radii t h).choose_spec
  have ev : ∀ᶠ t in 𝓝[<] T, t ∈ Ioo t₀ T := by
    filter_upwards [self_mem_nhdsWithin,(mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds ht) :
      Ioi t₀ ∈ 𝓝[<] T)] with t hT h₀ using ⟨h₀,hT⟩
  have pos : ∀ᶠ t in 𝓝[<] T, 0<R t := ev.mono fun t h =>
    (mul_pos hL (sq_pos_of_pos (sub_pos.mpr h.2))).trans_le (tracked t h).1.1
  have last : Tendsto (fun t : ℝ => U*(T-t)^2) (𝓝[<] T) (𝓝 0) := by
    have ch : Continuous (fun t : ℝ => U*(T-t)^2) := by fun_prop
    simpa using (ch.tendsto T).mono_left (nhdsWithin_le_nhds (s:=Iio T))
  have shrinks : Tendsto R (𝓝[<] T) (𝓝 0) :=
    squeeze_zero' (pos.mono fun _ h => h.le) (ev.mono fun t h => (tracked t h).1.2) last
  exact ⟨R,no_strong_trace_of_mass_radius hK pos shrinks (ev.mono fun t h => (tracked t h).2),tracked⟩

/-- A positive physical mass level and uniform finite-rank flux windows
give the quadratic concentration of that same level on a singular strong
solution. Each finite-rank orbit may have its own mass radius and endpoint. -/
theorem mass_rate_from_tracking {m : ℕ → ℕ} {τ : ℕ → ℝ}
    (z : (n : ℕ) → Fin (count (m n)) → ℂ) {ρ : ℕ → ℝ → ℝ} {e : ℕ → ℝ → ℝ → ℂ}
    {t₀ T K c C M : ℝ} (hm : Tendsto m atTop atTop) (hτ : Tendsto τ atTop (𝓝 T))
    (ht : t₀<T) (hK : 0<K) (hc : 0<c) (hcC : c≤C)
    (hzero : Tendsto (fun n => Real.sqrt (ρ n (τ n))) atTop (𝓝 0))
    (track : FluxTracking (physicalField m τ z) e ρ τ K t₀ c C)
    (hM : 0≤M) (ball : ∀ n t, t∈Ioo t₀ (τ n) → ‖fields m τ z n t‖≤M)
    (measurements : sampledBound (fields m τ z) t₀ T) :
    massConcentrationSolution t₀ T K ((c/2)^2) ((2*C)^2) := by
  obtain ⟨k,hk,Q,hQ,cont,pde,space,weak⟩ := strong_limit_of_sampled_orbits z hm hτ hM ball measurements
  obtain ⟨R,sing,clock⟩ := mass_clock_of_weak_slices z hk hτ ht hK hc hcC hzero track weak
  exact ⟨Q,R,fun t _ => (hQ t).2,cont,pde,space,⟨M,fun t _ => (hQ t).1⟩,sing,clock⟩

theorem mass_rate_of_galerkin_flux {m : ℕ → ℕ} {τ : ℕ → ℝ}
    (z : (n : ℕ) → Fin (count (m n)) → ℂ) {ρ : ℕ → ℝ → ℝ} {t₀ T K c C M : ℝ}
    (hm : Tendsto m atTop atTop) (hτ : Tendsto τ atTop (𝓝 T)) (ht : t₀<T) (hK : 0<K)
    (hc : 0<c) (hcC : c≤C) (hzero : Tendsto (fun n => Real.sqrt (ρ n (τ n))) atTop (𝓝 0))
    (cont : ∀ n, ContinuousOn (ρ n) (Icc t₀ (τ n)))
    (pos : ∀ n t, t∈Ioo t₀ (τ n) → 0<ρ n t)
    (level : ∀ n t, t∈Ioo t₀ (τ n) → massInside (physicalField m τ z n) t (ρ n t) = K*(ρ n t)^2)
    (trans : ∀ n t, t∈Ioo t₀ (τ n) → transverse K (physicalField m τ z n) t (ρ n t) ≠ 0)
    (flux : ∀ n t, t∈Ioo t₀ (τ n) →
      c*Real.sqrt (ρ n t) ≤ effectiveFlux (physicalField m τ z n) (orbitResidual (m n) (τ n) (z n)) t (ρ n t) /
        transverse K (physicalField m τ z n) t (ρ n t) ∧
      effectiveFlux (physicalField m τ z n) (orbitResidual (m n) (τ n) (z n)) t (ρ n t) /
        transverse K (physicalField m τ z n) t (ρ n t) ≤ C*Real.sqrt (ρ n t))
    (hM : 0≤M) (ball : ∀ n t, t∈Ioo t₀ (τ n) → ‖fields m τ z n t‖≤M)
    (measurements : sampledBound (fields m τ z) t₀ T) : massConcentrationSolution t₀ T K ((c/2)^2) ((2*C)^2) := by
  exact mass_rate_from_tracking z hm hτ ht hK hc hcC hzero
    (tracking_of_galerkin_flux z cont pos level trans flux) hM ball measurements

/-- The exact distributional equation, weak energy continuity, terminal
singularity and the same two-sided physical radius rate require only the
uniform energy bound and the mass/flux conditions. -/
def weakMassConcentrationSolution (a T K L U : ℝ) : Prop :=
  ∃ Q : ℝ → RayL2, ∃ R : ℝ → ℝ,
    (∀ t ∈ Ioo a T, PositiveRay (Q t)) ∧
    (∀ v : RayL2, ContinuousOn (fun t => ⟪v,Q t⟫_ℂ) (Ioo a T)) ∧
    satisfiesHartree Q a T ∧ (∃ M : ℝ, ∀ t ∈ Ioo a T, ‖Q t‖≤M) ∧
    (∀ z : RayL2, ¬ Tendsto Q (𝓝[<] T) (𝓝 z)) ∧
    ∀ t ∈ Ioo a T, R t ∈ Icc (L*(T-t)^2) (U*(T-t)^2) ∧
      ballMass (Q t) (R t)=K*(R t)^2

theorem weak_mass_rate_of_galerkin_flux {m : ℕ → ℕ} {τ : ℕ → ℝ}
    (z : (n : ℕ) → Fin (count (m n)) → ℂ) {ρ : ℕ → ℝ → ℝ} {t₀ T K c C M : ℝ}
    (hm : Tendsto m atTop atTop) (hτ : Tendsto τ atTop (𝓝 T)) (ht : t₀<T) (hK : 0<K)
    (hc : 0<c) (hcC : c≤C) (hzero : Tendsto (fun n => Real.sqrt (ρ n (τ n))) atTop (𝓝 0))
    (cont_ρ : ∀ n, ContinuousOn (ρ n) (Icc t₀ (τ n)))
    (pos : ∀ n t, t∈Ioo t₀ (τ n) → 0<ρ n t)
    (level : ∀ n t, t∈Ioo t₀ (τ n) → massInside (physicalField m τ z n) t (ρ n t) = K*(ρ n t)^2)
    (trans : ∀ n t, t∈Ioo t₀ (τ n) → transverse K (physicalField m τ z n) t (ρ n t) ≠ 0)
    (flux : ∀ n t, t∈Ioo t₀ (τ n) →
      c*Real.sqrt (ρ n t) ≤ effectiveFlux (physicalField m τ z n) (orbitResidual (m n) (τ n) (z n)) t (ρ n t) /
        transverse K (physicalField m τ z n) t (ρ n t) ∧
      effectiveFlux (physicalField m τ z n) (orbitResidual (m n) (τ n) (z n)) t (ρ n t) /
        transverse K (physicalField m τ z n) t (ρ n t) ≤ C*Real.sqrt (ρ n t))
    (hM : 0≤M) (ball : ∀ n t, t∈Ioo t₀ (τ n) → ‖fields m τ z n t‖≤M)
    : weakMassConcentrationSolution t₀ T K ((c/2)^2) ((2*C)^2) := by
  obtain ⟨k,hk,Q,hQ,pde,cont,_,weak⟩ := physical_limit_of_bounded_orbits z hm hτ hM ball
  have track := tracking_of_galerkin_flux z cont_ρ pos level trans flux
  obtain ⟨R,sing,clock⟩ := mass_clock_of_weak_slices z hk hτ ht hK hc hcC hzero track weak
  exact ⟨Q,R,fun t _ => (hQ t).2,cont,pde,⟨M,fun t _ => (hQ t).1⟩,sing,clock⟩

#print axioms weak_mass_rate_of_galerkin_flux
#print axioms mass_rate_from_tracking
#print axioms mass_rate_of_galerkin_flux
end HBL.TypeIIDynamicSelection.GalerkinMassBlowup
