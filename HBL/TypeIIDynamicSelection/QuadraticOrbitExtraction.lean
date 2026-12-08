import HBL.TypeIIDynamicSelection.QuadraticWeakCompactness
import HBL.TypeIIDynamicSelection.QuadraticWeakSeparation

/-! Compactness of actual energy-bounded finite-endpoint Hartree solutions.
The common subsequence, the limiting trajectory, and its weak law are conclusions. -/
noncomputable section
open Set Filter MeasureTheory TopologicalSpace
open scoped Topology InnerProductSpace ENNReal ContDiff
namespace HBL.TypeIIDynamicSelection.QuadraticOrbitExtraction
open HBL.TypeIIDynamicSelection.TerminalMassRigidity
open HBL.TypeIIDynamicSelection.QuadraticTypeII
open HBL.TypeIIDynamicSelection.QuadraticWeakLimit
open HBL.TypeIIDynamicSelection.QuadraticWeakCompactness
open HBL.TypeIIDynamicSelection.QuadraticWeakEnergyClosure

private abbrev WeakTo (q : ℕ → RayL2) (z : RayL2) : Prop :=
  ∀ w : RayL2, Tendsto (fun n => ⟪w,q n⟫_ℂ) atTop (𝓝 ⟪w,z⟫_ℂ)

private abbrev PositiveRay (z : RayL2) : Prop := ∀ᵐ r : ℝ, r ≤ 0 → z r = 0

private theorem one_subsequence {q : ℕ → RayL2} {M : ℝ} (h : ∀ n, ‖q n‖ ≤ M) :
    ∃ k : ℕ → ℕ, StrictMono k ∧ ∃ z : RayL2, ‖z‖ ≤ M ∧ WeakTo (fun n => q (k n)) z := by
  obtain ⟨k,hk,z,hz⟩ := countable_energy_subsequence (q := fun n _ => q n)
    (M := fun _ => M) (fun n _ => h n)
  exact ⟨k,hk,z 0,(hz 0).1,(hz 0).2⟩

private theorem densely_approach (t : ℝ) :
    ∃ j : ℕ → ℕ, Tendsto (fun n => denseSeq ℝ (j n)) atTop (𝓝 t) := by
  have hcl : t ∈ closure (range (denseSeq ℝ)) := denseRange_denseSeq ℝ t
  obtain ⟨d,hd,h⟩ := mem_closure_iff_seq_limit.mp hcl
  let j (n : ℕ) := Classical.choose (hd n)
  have hj (n : ℕ) : denseSeq ℝ (j n) = d n := Classical.choose_spec (hd n)
  exact ⟨j,h.congr (fun n => (hj n).symm)⟩

/-- Dense-time limits determine all weak cluster points even when the sequence is
sampled at moving times. Only intervals eventually contained in the horizon enter. -/
private theorem cluster_distance {Qn : ℕ → ℝ → RayL2} {Tn : ℕ → ℝ} {t₀ T M t : ℝ}
    (hT : Tendsto Tn atTop (𝓝 T)) (hsol : ∀ n, satisfiesHartree (Qn n) t₀ (Tn n))
    (hball : ∀ n x, ‖Qn n x‖ ≤ M) (ht : t ∈ Ioo t₀ T)
    {k a : ℕ → ℕ} (hk : Tendsto k atTop atTop) (ha : Tendsto a atTop atTop)
    {d : ℝ} (hd : d ∈ Ioo t₀ T) {z D : RayL2} {y : ℕ → ℝ} (hy : Tendsto y atTop (𝓝 t))
    (hz : WeakTo (fun n => Qn (k (a n)) (y n)) z) (hD : WeakTo (fun n => Qn (k n) d) D)
    (φ : ℝ → ℝ) (hc : Continuous φ) (hs : HasCompactSupport φ) {B : ℝ}
    (hLip : ∀ (Q : ℝ → RayL2) (a b : ℝ), satisfiesHartree Q a b →
      (∀ x ∈ Ioo a b, ‖Q x‖ ≤ M) → ∀ x ∈ Ioo a b, ∀ v ∈ Ioo a b,
        ‖testedField φ (Q v) - testedField φ (Q x)‖ ≤ B * ‖v-x‖) :
    ‖testedField φ z - testedField φ D‖ ≤ B * ‖t-d‖ := by
  have he := hT.comp (hk.comp ha)
  have heY := hy.eventually_lt he ht.2
  have hb := hy.eventually (Ioi_mem_nhds ht.1)
  have heD := he.eventually (Ioi_mem_nhds hd.2)
  apply le_of_tendsto_of_tendsto
    (((testedField_of_weak_energy hz φ hc hs).sub
      ((testedField_of_weak_energy hD φ hc hs).comp ha)).norm)
    ((hy.sub_const d).norm.const_mul B)
  filter_upwards [heY,hb,heD] with n h1 h2 h3
  exact hLip (Qn (k (a n))) _ _ (hsol _) (fun x _ => hball _ x)
    d ⟨hd.1,h3⟩ (y n) ⟨h2,h1⟩

private theorem extract_bounded {Qn : ℕ → ℝ → RayL2} {Tn : ℕ → ℝ} {t₀ T M : ℝ}
    (hT : Tendsto Tn atTop (𝓝 T))
    (hsol : ∀ n, satisfiesHartree (Qn n) t₀ (Tn n))
    (hball : ∀ n t, ‖Qn n t‖ ≤ M) (hpos : ∀ n t, PositiveRay (Qn n t))
    (hsep : ∀ {v w : RayL2}, PositiveRay v → PositiveRay w →
      (∀ φ : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ Ioi 0 →
        testedField φ v = testedField φ w) → v = w)
    (hposlim : ∀ {q : ℕ → RayL2} {z : RayL2}, (∀ n, PositiveRay (q n)) → WeakTo q z → PositiveRay z) :
    ∃ k : ℕ → ℕ, StrictMono k ∧ ∃ Q : ℝ → RayL2,
      (∀ t, ‖Q t‖ ≤ M ∧ PositiveRay (Q t)) ∧ satisfiesHartree Q t₀ T ∧
      ∀ t ∈ Ioo t₀ T, ∀ a : ℕ → ℕ, ∀ y : ℕ → ℝ, Tendsto a atTop atTop →
        Tendsto y atTop (𝓝 t) → WeakTo (fun n => Qn (k (a n)) (y n)) (Q t) := by
  obtain ⟨k,hk,D,hD⟩ := countable_energy_subsequence (q := fun n j => Qn n (denseSeq ℝ j))
    (M := fun _ => M) (fun n j => hball n _)
  choose u hu Q hQ hwQ using fun t : ℝ => one_subsequence (q := fun n => Qn (k n) t) (fun n => hball _ _)
  have hQpos (t : ℝ) : PositiveRay (Q t) := hposlim (fun _ => hpos _ _) (hwQ t)
  have hJoint (t : ℝ) (ht : t ∈ Ioo t₀ T) (a : ℕ → ℕ) (y : ℕ → ℝ)
      (ha : Tendsto a atTop atTop) (hy : Tendsto y atTop (𝓝 t)) :
      WeakTo (fun n => Qn (k (a n)) (y n)) (Q t) := by
    intro w
    apply tendsto_of_subseq_tendsto
    intro b hb
    obtain ⟨c,hc,z,_,hz⟩ := one_subsequence (q := fun n => Qn (k (a (b n))) (y (b n))) (fun n => hball _ _)
    have heq : z = Q t := by
      apply hsep (hposlim (fun _ => hpos _ _) hz) (hQpos t)
      intro φ hφ hs hs0
      obtain ⟨B,hLip⟩ := tested_time_lipschitz M φ hφ hs hs0
      obtain ⟨j,hj⟩ := densely_approach t
      have hevent := hj.eventually (isOpen_Ioo.mem_nhds ht)
      have hlim := ((tendsto_const_nhds (x := t)).sub hj).norm.const_mul B
      have hle : ‖testedField φ z - testedField φ (Q t)‖ ≤ 0 := by
        apply le_of_tendsto_of_tendsto tendsto_const_nhds
          (show Tendsto (fun n => B * ‖t - denseSeq ℝ (j n)‖ + B * ‖t - denseSeq ℝ (j n)‖)
            atTop (𝓝 0) by simpa using hlim.add hlim)
        filter_upwards [hevent] with n hn
        have h1 := cluster_distance hT hsol hball ht hk.tendsto_atTop
          (ha.comp (hb.comp hc.tendsto_atTop)) hn (hy.comp (hb.comp hc.tendsto_atTop))
          hz (hD (j n)).2 φ hφ.continuous hs hLip
        have h2 := cluster_distance hT hsol hball ht hk.tendsto_atTop
          (hu t).tendsto_atTop hn (tendsto_const_nhds (x := t))
          (hwQ t) (hD (j n)).2 φ hφ.continuous hs hLip
        calc
          _ ≤ ‖testedField φ z - testedField φ (D (j n))‖ +
              ‖testedField φ (D (j n)) - testedField φ (Q t)‖ := by simpa only [dist_eq_norm] using dist_triangle (testedField φ z) (testedField φ (D (j n))) (testedField φ (Q t))
          _ ≤ _ := add_le_add h1 (by rwa [norm_sub_rev])
      exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hle (norm_nonneg _)))
    exact ⟨c,heq ▸ hz w⟩
  exact ⟨k,hk,Q,fun t => ⟨hQ t,hQpos t⟩,
    satisfiesHartree_of_joint_weak_energy (hT.comp hk.tendsto_atTop) (fun n => hsol (k n)) hJoint,hJoint⟩


/-- Uniform energy on the actual finite horizons suffices to extract a common
subsequence solving the physical weak law on the limiting open interval. No
convergence hypothesis, terminal extension of the equation, mass estimate, or
spacetime norm is needed for this conclusion. -/
theorem exists_weak_hartree_limit {Qn : ℕ → ℝ → RayL2} {Tn : ℕ → ℝ} {t₀ T M : ℝ}
    (hM : 0 ≤ M) (hT : Tendsto Tn atTop (𝓝 T))
    (hsol : ∀ n, satisfiesHartree (Qn n) t₀ (Tn n))
    (hball : ∀ n t, t ∈ Ioo t₀ (Tn n) → ‖Qn n t‖ ≤ M)
    (hpos : ∀ n t, t ∈ Ioo t₀ (Tn n) → ∀ᵐ r : ℝ, r ≤ 0 → Qn n t r = 0) :
    ∃ k : ℕ → ℕ, StrictMono k ∧ ∃ Q : ℝ → RayL2,
      (∀ t, ‖Q t‖ ≤ M ∧ ∀ᵐ r : ℝ, r ≤ 0 → Q t r = 0) ∧ satisfiesHartree Q t₀ T ∧
      ∀ t ∈ Ioo t₀ T, ∀ a : ℕ → ℕ, ∀ y : ℕ → ℝ, Tendsto a atTop atTop →
        Tendsto y atTop (𝓝 t) → ∀ w : RayL2,
          Tendsto (fun n => ⟪w,Qn (k (a n)) (y n)⟫_ℂ) atTop (𝓝 ⟪w,Q t⟫_ℂ) := by
  classical
  let V (n : ℕ) (t : ℝ) : RayL2 := if t ∈ Ioo t₀ (Tn n) then Qn n t else 0
  have hV (n : ℕ) (t : ℝ) (ht : t ∈ Ioo t₀ (Tn n)) : V n t = Qn n t := ite_eq_left ht
  have hVs (n : ℕ) : satisfiesHartree (V n) t₀ (Tn n) := by
    intro t ht φ hφ hc hs
    change HasDerivAt (fun x => testedField φ (V n x)) (testedRHS φ (V n t)) t
    rw [hV n t ht]
    apply (hsol n t ht φ hφ hc hs).congr_of_eventuallyEq
    filter_upwards [isOpen_Ioo.mem_nhds ht] with x hx
    rw [hV n x hx]
    rfl
  have hVb (n : ℕ) (t : ℝ) : ‖V n t‖ ≤ M := by
    by_cases ht : t ∈ Ioo t₀ (Tn n)
    · exact (hV n t ht) ▸ hball n t ht
    · simpa only [V,ite_eq_right ht,norm_zero] using hM
  have hVp (n : ℕ) (t : ℝ) : PositiveRay (V n t) := by
    by_cases ht : t ∈ Ioo t₀ (Tn n)
    · exact (hV n t ht) ▸ hpos n t ht
    · change ∀ᵐ r : ℝ, r ≤ 0 → (if t ∈ Ioo t₀ (Tn n) then Qn n t else 0) r = 0
      simp only [ht,ite_false]
      filter_upwards [Lp.coeFn_zero (E:=ℂ) (p:=2) (μ:=(volume : Measure ℝ))] with r hr
      exact fun _ => hr
  obtain ⟨k,hk,Q,hQ,hs,hj⟩ := extract_bounded hT hVs hVb hVp
    (fun hp hy ht => testedField_separates_positive hp hy ht) (fun hp hw => positive_of_weak hp hw)
  refine ⟨k,hk,Q,hQ,hs,fun t ht a y ha hy w => ?_⟩
  apply (hj t ht a y ha hy w).congr'
  have he := hT.comp (hk.tendsto_atTop.comp ha)
  filter_upwards [hy.eventually (Ioi_mem_nhds ht.1),hy.eventually_lt he ht.2] with n hn hn'
  exact congrArg (fun v : RayL2 => ⟪w,v⟫_ℂ) (hV (k (a n)) (y n) ⟨hn,hn'⟩)

#print axioms exists_weak_hartree_limit
end HBL.TypeIIDynamicSelection.QuadraticOrbitExtraction
