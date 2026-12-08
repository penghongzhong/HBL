import HBL.TypeIIDynamicSelection.QuadraticOrbitExtraction
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! Vanishing integrated error for the original radial Hartree law.
The allowed error controls the two endpoints jointly on each interior window. -/
noncomputable section
open Set Filter MeasureTheory TopologicalSpace
open scoped Topology InnerProductSpace ENNReal ContDiff
namespace HBL.TypeIIDynamicSelection.GalerkinConsistency
open TerminalMassRigidity QuadraticTypeII QuadraticWeakLimit QuadraticWeakCompactness QuadraticWeakEnergyClosure

def incrementConsistent (A : ℕ → ℝ → RayL2) (t₀ T : ℝ) : Prop :=
  ∀ φ : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ Ioi 0 →
    ∀ a b : ℝ, t₀<a → a<b → b<T → ∀ ε : ℝ, 0<ε → ∀ᶠ n in atTop,
      ∀ u ∈ Icc a b, ∀ v ∈ Icc a b,
        ‖testedField φ (A n v)-testedField φ (A n u)-(∫ t in u..v, testedRHS φ (A n t))‖ ≤ ε

abbrev WeakTo (q : ℕ → RayL2) (z : RayL2) := ∀ w : RayL2, Tendsto (fun n => ⟪w,q n⟫_ℂ) atTop (𝓝 ⟪w,z⟫_ℂ)
abbrev PositiveRay (z : RayL2) : Prop := ∀ᵐ r : ℝ, r ≤ 0 → z r = 0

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

private theorem oscillation {A : ℕ → ℝ → RayL2} {t₀ T M : ℝ}
    (h : incrementConsistent A t₀ T) (ball : ∀ n t, ‖A n t‖≤M)
    (φ : ℝ → ℝ) (hf : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (hs : tsupport φ ⊆ Ioi 0) :
    ∃ B : ℝ, ∀ a b : ℝ, t₀<a → a<b → b<T → ∀ ε : ℝ, 0<ε → ∀ᶠ n in atTop,
      ∀ u ∈ Icc a b, ∀ v ∈ Icc a b, ‖testedField φ (A n v)-testedField φ (A n u)‖ ≤ B*‖v-u‖+ε := by
  obtain ⟨B,H⟩ := testedRHS_bounded_on_ball M φ hf hc hs
  refine ⟨B,fun a b ha hab hb ε he => ?_⟩
  filter_upwards [h φ hf hc hs a b ha hab hb ε he] with n hn
  intro u hu v hv
  have hi := intervalIntegral.norm_integral_le_of_norm_le_const
    (a:=u) (b:=v) (f:=fun t => testedRHS φ (A n t)) (fun x _ => H _ (ball n x))
  have tr := norm_add_le (testedField φ (A n v)-testedField φ (A n u)-(∫ t in u..v, testedRHS φ (A n t)))
    (∫ t in u..v, testedRHS φ (A n t))
  rw [sub_add_cancel] at tr
  rw [Real.norm_eq_abs]; linarith [hn u hu v hv]

private theorem cluster_distance {A : ℕ → ℝ → RayL2} {t₀ T t d : ℝ}
    (ht : t∈Ioo t₀ T) (hd : d∈Ioo t₀ T) {k a : ℕ → ℕ} (hk : Tendsto k atTop atTop)
    (ha : Tendsto a atTop atTop) {z D : RayL2} {y : ℕ → ℝ} (hy : Tendsto y atTop (𝓝 t))
    (hz : WeakTo (fun n => A (k (a n)) (y n)) z) (hD : WeakTo (fun n => A (k n) d) D)
    (φ : ℝ → ℝ) (hc : Continuous φ) (hs : HasCompactSupport φ) {B : ℝ}
    (osc : ∀ a b : ℝ, t₀<a → a<b → b<T → ∀ ε : ℝ, 0<ε → ∀ᶠ n in atTop,
      ∀ u ∈ Icc a b, ∀ v ∈ Icc a b, ‖testedField φ (A n v)-testedField φ (A n u)‖ ≤ B*‖v-u‖+ε) :
    ‖testedField φ z-testedField φ D‖ ≤ B*‖t-d‖ := by
  obtain ⟨l,hl,hl'⟩ := exists_between (lt_min ht.1 hd.1)
  obtain ⟨r,hr',hr⟩ := exists_between (max_lt ht.2 hd.2)
  have ld := lt_min_iff.mp hl'
  have rd := max_lt_iff.mp hr'
  apply le_of_forall_pos_le_add
  intro ε he
  apply le_of_tendsto_of_tendsto
    (((testedField_of_weak_energy hz φ hc hs).sub ((testedField_of_weak_energy hD φ hc hs).comp ha)).norm)
    (((hy.sub_const d).norm.const_mul B).add_const ε)
  filter_upwards [hy.eventually (Ioo_mem_nhds ld.1 rd.1),
    (hk.comp ha).eventually (osc l r hl (ld.1.trans rd.1) hr ε he)] with n hn hosc
  exact hosc d ⟨ld.2.le,rd.2.le⟩ _ ⟨hn.1.le,hn.2.le⟩
/-- A single subsequence converges weakly, including along every moving
time sequence. None of the finite approximations is required to solve the
original PDE exactly. -/
theorem extract_consistent {Qn : ℕ → ℝ → RayL2} {t₀ T M : ℝ}
    (cons : incrementConsistent Qn t₀ T)
    (hball : ∀ n t, ‖Qn n t‖ ≤ M) (hpos : ∀ n t, PositiveRay (Qn n t)) :
    ∃ k : ℕ → ℕ, StrictMono k ∧ ∃ Q : ℝ → RayL2,
      (∀ t, ‖Q t‖ ≤ M ∧ PositiveRay (Q t)) ∧
      ∀ t ∈ Ioo t₀ T, ∀ a : ℕ → ℕ, ∀ y : ℕ → ℝ, Tendsto a atTop atTop →
        Tendsto y atTop (𝓝 t) → WeakTo (fun n => Qn (k (a n)) (y n)) (Q t) := by
  obtain ⟨k,hk,D,hD⟩ := countable_energy_subsequence (q := fun n j => Qn n (denseSeq ℝ j))
    (M := fun _ => M) (fun n j => hball n _)
  choose u hu Q hQ hwQ using fun t : ℝ => one_subsequence (q := fun n => Qn (k n) t) (fun n => hball _ _)
  have hQpos (t : ℝ) : PositiveRay (Q t) := positive_of_weak (fun _ => hpos _ _) (hwQ t)
  have hJoint (t : ℝ) (ht : t ∈ Ioo t₀ T) (a : ℕ → ℕ) (y : ℕ → ℝ)
      (ha : Tendsto a atTop atTop) (hy : Tendsto y atTop (𝓝 t)) :
      WeakTo (fun n => Qn (k (a n)) (y n)) (Q t) := by
    intro w
    apply tendsto_of_subseq_tendsto
    intro b hb
    obtain ⟨c,hc,z,_,hz⟩ := one_subsequence (q := fun n => Qn (k (a (b n))) (y (b n))) (fun n => hball _ _)
    have heq : z = Q t := by
      apply testedField_separates_positive (positive_of_weak (fun _ => hpos _ _) hz) (hQpos t)
      intro φ hφ hs hs0
      obtain ⟨B,hLip⟩ := oscillation cons hball φ hφ hs hs0
      obtain ⟨j,hj⟩ := densely_approach t
      have hevent := hj.eventually (isOpen_Ioo.mem_nhds ht)
      have hlim := ((tendsto_const_nhds (x := t)).sub hj).norm.const_mul B
      have hle : ‖testedField φ z - testedField φ (Q t)‖ ≤ 0 := by
        apply le_of_tendsto_of_tendsto tendsto_const_nhds
          (show Tendsto (fun n => B * ‖t - denseSeq ℝ (j n)‖ + B * ‖t - denseSeq ℝ (j n)‖)
            atTop (𝓝 0) by simpa using hlim.add hlim)
        filter_upwards [hevent] with n hn
        have h1 := cluster_distance ht hn hk.tendsto_atTop
          (ha.comp (hb.comp hc.tendsto_atTop)) (hy.comp (hb.comp hc.tendsto_atTop))
          hz (hD (j n)).2 φ hφ.continuous hs hLip
        have h2 := cluster_distance ht hn hk.tendsto_atTop
          (hu t).tendsto_atTop (tendsto_const_nhds (x := t))
          (hwQ t) (hD (j n)).2 φ hφ.continuous hs hLip
        calc
          _ ≤ ‖testedField φ z - testedField φ (D (j n))‖ +
              ‖testedField φ (D (j n)) - testedField φ (Q t)‖ := by simpa only [dist_eq_norm] using dist_triangle (testedField φ z) (testedField φ (D (j n))) (testedField φ (Q t))
          _ ≤ _ := add_le_add h1 (by rwa [norm_sub_rev])
      exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hle (norm_nonneg _)))
    exact ⟨c,heq ▸ hz w⟩
  exact ⟨k,hk,Q,fun t => ⟨hQ t,hQpos t⟩,hJoint⟩

#print axioms extract_consistent
end HBL.TypeIIDynamicSelection.GalerkinConsistency
