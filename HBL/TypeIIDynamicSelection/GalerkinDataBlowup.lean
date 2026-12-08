import HBL.TypeIIDynamicSelection.QuadraticGalerkinSequence
import HBL.TypeIIDynamicSelection.GalerkinHorizon

/-! A criterion on terminal coefficient vectors alone. The approximating
orbits are fixed by the projected physical Hartree vector field. Their
evolution, distributional consistency and weak limit are all constructed. -/
noncomputable section
open Filter Set MeasureTheory
open scoped Topology InnerProductSpace ENNReal ContDiff
namespace HBL.TypeIIDynamicSelection.GalerkinDataBlowup
open TerminalMassRigidity QuadraticTypeII QuadraticWeakLimit QuadraticGalerkinHierarchy
open QuadraticGalerkinSequence GalerkinHorizon GalerkinConsistency

abbrev fields (m : ℕ → ℕ) (ends : ℕ → ℝ) (z : (n : ℕ) → Fin (count (m n)) → ℂ) :=
  fun n => orbit (m n) (ends n) (z n)

/-- Three quantitative requirements on finite systems before their terminal
times: a common critical bound, a local spacetime bound and a threshold
measurement at, and away from, the proposed length. -/
structure Bounds (A : ℕ → ℝ → RayL2) (ends : ℕ → ℝ) (t₀ T M c C : ℝ) (length : ℝ → ℝ) : Prop where
  energy : ∀ n t, t∈Ioo t₀ (ends n) → ‖A n t‖≤M
  spacetime : ∀ a b : ℝ, t₀<a → a<b → b<T → ∃ K : ℝ≥0∞, K<⊤ ∧
    ∀ᶠ n in atTop, AEMeasurable (fun t => radialGradientSixth (A n t)) (volume.restrict (Icc a b)) ∧
      (∫⁻ t in Icc a b, (radialGradientSixth (A n t))^(1/3:ℝ)) ≤ K
  concentration : ∀ᶠ t in 𝓝[<] T, ∀ᶠ n in atTop,
    1/2≤probe (energyPrimitive (A n t)) (length t) ∧ ∀ r : ℝ, 0<r →
      (r<c*length t ∨ C*length t<r) → probe (energyPrimitive (A n t)) r≤3/8

theorem existence_at_length {m : ℕ → ℕ} {length : ℝ → ℝ}
    {τ : ℕ → ℝ} (z : (n : ℕ) → Fin (count (m n)) → ℂ)
    {t₀ T M c C : ℝ} (hm : Tendsto m atTop atTop) (hτ : Tendsto τ atTop (𝓝 T))
    (ht : t₀<T) (hM : 0≤M) (hc : 0<c) (hcC : c≤C)
    (hpos : ∀ᶠ t in 𝓝[<] T, 0<length t) (hlen : Tendsto length (𝓝[<] T) (𝓝 0))
    (h : Bounds (fields m τ z) τ t₀ T M c C length) :
    ∃ t₁ : ℝ, t₀<t₁ ∧ t₁<T ∧ ∃ Q : ℝ → RayL2,
      (∀ t, ‖Q t‖≤M ∧ PositiveRay (Q t)) ∧ ContinuousOn Q (Ico t₁ T) ∧
      satisfiesHartree Q t₁ T ∧ localStrichartz Q t₁ T ∧
      (∀ v : RayL2, ¬ Tendsto Q (𝓝[<] T) (𝓝 v)) ∧ ∀ᶠ t in 𝓝[<] T,
        (0<length t ∧ 1/2≤probe (energyPrimitive (Q t)) (length t)) ∧
        ∀ r : ℝ, 0<r → 1/2≤probe (energyPrimitive (Q t)) r → c*length t≤r ∧ r≤C*length t := by
  apply concentration_from_finite_windows (A:=fields m τ z) ht hτ hM hc hcC hpos hlen
  · apply orbit_consistent hm τ z
    intro a b ha _ hb
    refine ⟨M,hM,?_⟩
    filter_upwards [hτ.eventually (Ioi_mem_nhds hb)] with n hn t hmem
    exact h.energy n t ⟨ha.trans_le hmem.1,hmem.2.trans_lt hn⟩
  · exact h.energy
  · exact fun n t _ => orbit_positive _ _ _ t
  · exact fun n => orbit_continuous _ _ _
  · exact h.spacetime
  · exact h.concentration

/-- The published project goal follows for the quadratic length from bounds
on the automatically solved finite polynomial systems. -/
theorem quadratic_of_terminal_data {m : ℕ → ℕ} {τ : ℕ → ℝ}
    (z : (n : ℕ) → Fin (count (m n)) → ℂ) {t₀ T M c C : ℝ}
    (hm : Tendsto m atTop atTop) (hτ : Tendsto τ atTop (𝓝 T)) (ht : t₀<T)
    (hM : 0≤M) (hc : 0<c) (hcC : c≤C)
    (h : Bounds (fields m τ z) τ t₀ T M c C (fun t => (T-t)^2)) :
    existenceWithQuadraticRate := by
  have pos : ∀ᶠ t in 𝓝[<] T, 0<(T-t)^2 := by
    filter_upwards [self_mem_nhdsWithin] with t ht'
    exact pow_pos (sub_pos.mpr ht') _
  have ct : Continuous (fun t : ℝ => (T-t)^2) := by fun_prop
  have lim : Tendsto (fun t : ℝ => (T-t)^2) (𝓝[<] T) (𝓝 0) := by
    simpa using (ct.tendsto T).mono_left (nhdsWithin_le_nhds (s:=Iio T))
  obtain ⟨t₁,_,hlt,Q,bd,reg,law,space,sing,rate⟩ :=
    existence_at_length z hm hτ ht hM hc hcC pos lim h
  refine ⟨t₁,T,hlt,Q,fun t _ => (bd t).2,reg,law,space,⟨M,fun t _ => (bd t).1⟩,
    sing,c,C,hc,hcC,?_⟩
  exact rate.mono fun t hr => ⟨⟨(T-t)^2,hr.1⟩,hr.2⟩

#print axioms existence_at_length
#print axioms quadratic_of_terminal_data
end HBL.TypeIIDynamicSelection.GalerkinDataBlowup
