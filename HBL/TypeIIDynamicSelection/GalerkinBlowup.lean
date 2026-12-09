import HBL.TypeIIDynamicSelection.GalerkinLimit

/-! A compactness criterion with a freely chosen concentration length.
The finite trajectories need only approximate the equation in integrated
tests. The two probe inequalities can be read directly from their fields. -/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology InnerProductSpace ENNReal ContDiff
namespace HBL.TypeIIDynamicSelection.GalerkinBlowup
open TerminalMassRigidity QuadraticTypeII QuadraticWeakLimit QuadraticStrichartzLimit
open GalerkinConsistency GalerkinLimit

private theorem probe_converges {A : ℕ → RayL2} {q : RayL2} (hw : WeakTo A q) (r : ℝ) :
    Tendsto (fun n => probe (energyPrimitive (A n)) r) atTop (𝓝 (probe (energyPrimitive q) r)) :=
  (primitive_at_of_weak hw r).norm.div_const _

set_option maxHeartbeats 2400000 in
/-- The approximants may solve a finite system instead of the original PDE.
Inside the prescribed length interval only one witness radius is needed;
outside it a strict margin separates the observable from its threshold. -/
theorem existence_from_probes_with_regularity {A : ℕ → ℝ → RayL2} {t₀ T M c C : ℝ} {length : ℝ → ℝ}
    (ht : t₀<T) (hM : 0≤M) (_hc : 0<c) (_hcC : c≤C)
    (hposlen : ∀ᶠ t in 𝓝[<] T, 0<length t) (hlen : Tendsto length (𝓝[<] T) (𝓝 0))
    (cons : incrementConsistent A t₀ T) (ball : ∀ n t, ‖A n t‖≤M)
    (pos : ∀ n t, PositiveRay (A n t))
    (reg : ∀ a b : ℝ, t₀<a → a<b → b<T → ∀ᶠ n in atTop, ContinuousOn (A n) (Icc a b))
    (upgrade : ∀ (k : ℕ → ℕ), StrictMono k → ∀ Q : ℝ → RayL2,
      (∀ s ∈ Ioo t₀ T, ∀ j : ℕ → ℕ, ∀ y : ℕ → ℝ, Tendsto j atTop atTop →
        Tendsto y atTop (𝓝 s) → WeakTo (fun n => A (k (j n)) (y n)) (Q s)) →
      localStrichartz Q t₀ T)
    (det : ∀ᶠ t in 𝓝[<] T, ∀ᶠ n in atTop,
      1/2≤probe (energyPrimitive (A n t)) (length t) ∧ ∀ r : ℝ, 0<r →
        (r<c*length t ∨ C*length t<r) → probe (energyPrimitive (A n t)) r≤3/8) :
    ∃ t₁ : ℝ, t₀<t₁ ∧ t₁<T ∧ ∃ Q : ℝ → RayL2,
      (∀ t, ‖Q t‖≤M ∧ PositiveRay (Q t)) ∧ ContinuousOn Q (Ico t₁ T) ∧
      satisfiesHartree Q t₁ T ∧ localStrichartz Q t₁ T ∧
      (∀ z : RayL2, ¬ Tendsto Q (𝓝[<] T) (𝓝 z)) ∧
      ∀ᶠ t in 𝓝[<] T,
        (0<length t ∧ 1/2≤probe (energyPrimitive (Q t)) (length t)) ∧
        ∀ r : ℝ, 0<r → 1/2≤probe (energyPrimitive (Q t)) r → c*length t≤r ∧ r≤C*length t := by
  obtain ⟨k,hk,Q,hQ,joint⟩ := extract_consistent cons ball pos
  have cp : incrementConsistent (fun n => A (k n)) t₀ T :=
    fun φ hφ hcomp hs a b ha hab hb ε he => hk.tendsto_atTop.eventually (cons φ hφ hcomp hs a b ha hab hb ε he)
  have pde := hartree_of_consistency cp (fun n => ball (k n))
    (fun a b ha hab hb => hk.tendsto_atTop.eventually (reg a b ha hab hb)) joint
  have space := upgrade k hk Q joint
  have weak (w : RayL2) : ContinuousOn (fun s => ⟪w,Q s⟫_ℂ) (Ioo t₀ T) :=
    fun t h => (inner_continuousAt_of_joint (Qn:=fun n => A (k n)) h joint w).continuousWithinAt
  have cont := QuadraticStrongSolution.solution_continuousOn (Q:=Q) (M:=M+1)
    (by linarith) (fun t _ => by linarith [(hQ t).1]) space pde weak (fun t _ => (hQ t).2)
  have rate : ∀ᶠ t in 𝓝[<] T,
      (0<length t ∧ 1/2≤probe (energyPrimitive (Q t)) (length t)) ∧
      ∀ r : ℝ, 0<r → 1/2≤probe (energyPrimitive (Q t)) r → c*length t≤r ∧ r≤C*length t := by
    filter_upwards [det,hposlen,self_mem_nhdsWithin,
      (mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds ht) : Ioi t₀ ∈ 𝓝[<] T)] with t hd hp htT ht'
    have ww := joint t ⟨ht',htT⟩ id (fun _ => t) tendsto_id tendsto_const_nhds
    have valid := hk.tendsto_atTop.eventually hd
    refine ⟨⟨hp,le_of_tendsto_of_tendsto tendsto_const_nhds (probe_converges ww _) (valid.mono fun n h => h.1)⟩,?_⟩
    intro r hr hprobe
    by_contra! outside
    have o : r<c*length t ∨ C*length t<r := by
      by_cases h : c*length t≤r
      · exact Or.inr (outside h)
      · exact Or.inl (lt_of_not_ge h)
    have sm : probe (energyPrimitive (Q t)) r≤3/8 :=
      le_of_tendsto_of_tendsto (probe_converges ww r) tendsto_const_nhds
        (valid.mono fun n h => h.2 r hr o)
    linarith
  obtain ⟨t₁,h₁,h₂⟩ := exists_between ht
  refine ⟨t₁,h₁,h₂,Q,hQ,cont.mono (fun _ h => ⟨h₁.trans_le h.1,h.2⟩),
    (fun t h => pde t ⟨h₁.trans h.1,h.2⟩),(fun a b ha => space a b (h₁.trans ha)),?_,rate⟩
  intro z hz
  have zero := shrinking_probe_of_strong_limit hz hlen hposlen
  have : (1/2:ℝ)≤0 := le_of_tendsto_of_tendsto tendsto_const_nhds zero (rate.mono (fun t h => h.1.2))
  norm_num at this

theorem existence_from_consistent_probes {A : ℕ → ℝ → RayL2} {t₀ T M c C : ℝ} {length : ℝ → ℝ}
    (ht : t₀<T) (hM : 0≤M) (_hc : 0<c) (_hcC : c≤C)
    (hposlen : ∀ᶠ t in 𝓝[<] T, 0<length t) (hlen : Tendsto length (𝓝[<] T) (𝓝 0))
    (cons : incrementConsistent A t₀ T) (ball : ∀ n t, ‖A n t‖≤M)
    (pos : ∀ n t, PositiveRay (A n t))
    (reg : ∀ a b : ℝ, t₀<a → a<b → b<T → ∀ᶠ n in atTop, ContinuousOn (A n) (Icc a b))
    (spacetime : ∀ a b : ℝ, t₀<a → a<b → b<T → ∃ K : ℝ≥0∞, K<⊤ ∧
      ∀ᶠ n in atTop, AEMeasurable (fun t => radialGradientSixth (A n t)) (volume.restrict (Icc a b)) ∧
        (∫⁻ t in Icc a b, (radialGradientSixth (A n t))^(1/3:ℝ)) ≤ K)
    (det : ∀ᶠ t in 𝓝[<] T, ∀ᶠ n in atTop,
      1/2≤probe (energyPrimitive (A n t)) (length t) ∧ ∀ r : ℝ, 0<r →
        (r<c*length t ∨ C*length t<r) → probe (energyPrimitive (A n t)) r≤3/8) :
    ∃ t₁ : ℝ, t₀<t₁ ∧ t₁<T ∧ ∃ Q : ℝ → RayL2,
      (∀ t, ‖Q t‖≤M ∧ PositiveRay (Q t)) ∧ ContinuousOn Q (Ico t₁ T) ∧
      satisfiesHartree Q t₁ T ∧ localStrichartz Q t₁ T ∧
      (∀ z : RayL2, ¬ Tendsto Q (𝓝[<] T) (𝓝 z)) ∧
      ∀ᶠ t in 𝓝[<] T,
        (0<length t ∧ 1/2≤probe (energyPrimitive (Q t)) (length t)) ∧
        ∀ r : ℝ, 0<r → 1/2≤probe (energyPrimitive (Q t)) r → c*length t≤r ∧ r≤C*length t := by
  apply existence_from_probes_with_regularity ht hM _hc _hcC hposlen hlen cons ball pos reg _ det
  intro k hk Q joint
  apply localStrichartz_of_joint_weak_energy (Qn:=fun n => A (k n)) joint
  intro a b ha hab hb
  obtain ⟨K,hK,bound⟩ := spacetime a b ha hab hb
  exact ⟨K,hK,hk.tendsto_atTop.eventually bound⟩

#print axioms existence_from_probes_with_regularity
#print axioms existence_from_consistent_probes
end HBL.TypeIIDynamicSelection.GalerkinBlowup
