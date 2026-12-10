module
public import HBL.V7.Original35Corrected
import all HBL.V7.Original35Corrected
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Set.Finite.Lattice
public import Mathlib.Analysis.Calculus.Deriv.Add

/-!
A finite-order construction with a separate stage for order-neutral moves.
Rules may operate on actual functions. They need not be injective and there
is no discreteness assumption on the set of orders. This is a conditional
filtration lemma, not an assertion that the PDE supplies a catalogue.
-/
@[expose] public section
noncomputable section
open Set
namespace HBL.V7.Item40
open Item35

/-- Corrected global order after a degree-k inner interaction and
the degree-two free inverse. This includes the saturated compact core. -/
theorem inner_product {k : ℕ} (hk : k ≤ 7) (ρ μ : Fin k → ℝ) :
    (∑ i, order (ρ i) (1/4) (μ i)) ≤
    order (∑ i, ρ i) (1/4) ((∑ i, μ i) - 6 + k + 2) := by
  have h : max ((∑ i, μ i) - 6 + k + 2 + 1/2) 0 ≤ ∑ i, max (μ i + 1/2) 0 := by
    refine max_le ?_ (Finset.sum_nonneg fun _ _ => le_max_right _ _)
    have hh : (∑ i, (μ i + 1/2)) ≤ ∑ i, max (μ i + 1/2) 0 :=
      Finset.sum_le_sum fun _ _ => le_max_left _ _
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
        Finset.card_univ, Fintype.card_fin] at hh
    have hk' : (k : ℝ) ≤ 7 := by exact_mod_cast hk
    linarith
  unfold order
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
  linarith

/-- Each genuinely nonlinear vertex pays at least one other input. -/
theorem nonlinear_gain {k : ℕ} (hk : 2 ≤ k) (hk' : k ≤ 7) (ρ μ : Fin k → ℝ)
    {g : ℝ} (hg : 0 < g) (ha : ∀ i, g ≤ order (ρ i) (1/4) (μ i)) (i : Fin k) :
    order (ρ i) (1/4) (μ i) + g ≤
      order (∑ j, ρ j) (1/4) ((∑ j, μ j) - 6 + k + 2) := by
  let _ : Nontrivial (Fin k) := ⟨⟨⟨0,by omega⟩,⟨1,by omega⟩,by
    intro he; have := congrArg Fin.val he; exact Nat.zero_ne_one this⟩⟩
  obtain ⟨j, hj⟩ := exists_ne i
  apply le_trans _ (inner_product hk' ρ μ)
  have h := Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.subset_univ ({i,j} : Finset (Fin k)))
    (f := fun t => order (ρ t) (1/4) (μ t)) (fun t _ _ => hg.le.trans (ha t))
  rw [Finset.sum_pair hj.symm] at h
  exact (add_le_add_right (ha j) _).trans h

variable {X I : Type*}

/-- The index can include the region, output branch and truncated moment.
The domain predicate rules out applying an inverse to the wrong source. -/
structure System (X I : Type*) where
  seeds : Finset X
  arity : I → ℕ
  rule : (i : I) → (Fin (arity i) → X) → X
  allowed : (i : I) → (Fin (arity i) → X) → Prop
  ord : X → ℝ
  depth : ℕ
  stage : X → Fin (depth + 1)
  gap : ℝ
  gap_pos : 0 < gap
  seed_pos : ∀ x ∈ seeds, gap ≤ ord x
  nonempty : ∀ i, 0 < arity i
  advance : ∀ i a, allowed i a → (∀ j, gap ≤ ord (a j)) → ∀ j,
    ord (a j) + gap ≤ ord (rule i a) ∨
      (ord (a j) ≤ ord (rule i a) ∧ stage (a j) < stage (rule i a))

namespace System
variable (P : System X I)

inductive Generated : X → Prop
| base {x} (hx : x ∈ P.seeds) : Generated x
| node (i : I) (a : Fin (P.arity i) → X) (h : P.allowed i a)
    (pred : ∀ j, Generated (a j)) : Generated (P.rule i a)

def step (S : Set X) : Set X :=
  ⋃ i, P.rule i '' {a | (∀ j, a j ∈ S) ∧ P.allowed i a}

theorem finite_step [Finite I] {S : Set X} (hS : S.Finite) :
    (P.step S).Finite := by
  refine Set.finite_iUnion fun i => Set.Finite.image _ ?_
  have h : {a : Fin (P.arity i) → X | ∀ j, a j ∈ S}.Finite :=
    Set.Finite.pi' (t := fun _ => S) fun _ => hS
  exact h.subset fun _ ha => ha.1

theorem positive {x : X} (h : P.Generated x) : P.gap ≤ P.ord x := by
  induction h with
  | base hx => exact P.seed_pos _ hx
  | node i a ha _ ih =>
    let j : Fin (P.arity i) := ⟨0,P.nonempty i⟩
    rcases P.advance i a ha ih j with h | h
    · linarith [P.gap_pos, ih j]
    · exact (ih j).trans h.1

def unitGain : ℝ := P.gap / ((P.depth : ℝ)+1)
def score (x : X) : ℝ := P.ord x + P.unitGain * (P.stage x).val

theorem gain_pos : 0 < P.unitGain := div_pos P.gap_pos (by positivity)

theorem score_bounds (x : X) :
    P.ord x ≤ P.score x ∧ P.score x + P.unitGain ≤ P.ord x + P.gap := by
  have hp := P.gain_pos
  have h0 : (P.stage x).val ≤ P.depth := Nat.lt_succ_iff.mp (P.stage x).isLt
  have h1 : ((P.stage x).val : ℝ) ≤ P.depth := by exact_mod_cast h0
  have h2 : P.unitGain * ((P.depth : ℝ)+1) = P.gap :=
    div_mul_cancel₀ _ (by positivity)
  unfold score
  exact ⟨le_add_of_nonneg_right (by positivity), by
    linarith [mul_le_mul_of_nonneg_left h1 hp.le]⟩

theorem edge (i : I) (a : Fin (P.arity i) → X) (ha : P.allowed i a)
    (h : ∀ j, P.Generated (a j)) (j : Fin (P.arity i)) :
    P.score (a j) + P.unitGain ≤ P.score (P.rule i a) := by
  rcases P.advance i a ha (fun t => P.positive (h t)) j with hh | ⟨hh, hs⟩
  · exact ((P.score_bounds (a j)).2.trans hh).trans (P.score_bounds _).1
  · have hs' : (P.stage (a j)).val + 1 ≤ (P.stage (P.rule i a)).val := hs
    have hs'' : ((P.stage (a j)).val : ℝ) + 1 ≤ (P.stage (P.rule i a)).val :=
      by exact_mod_cast hs'
    unfold score
    linarith [mul_le_mul_of_nonneg_left hs'' P.gain_pos.le]

def low (A : ℝ) := {x | P.Generated x ∧ P.ord x < A}
def frontier (A : ℝ) := ((P.seeds : Set X) ∪ P.step (P.low A)) \ P.low A

theorem finite_score [Finite I] (n : ℕ) :
    {x | P.Generated x ∧ P.score x < n * P.unitGain}.Finite := by
  induction n with
  | zero =>
    apply Set.finite_empty.subset
    intro x hx
    obtain ⟨hg, hs⟩ := hx
    simp only [Nat.cast_zero, zero_mul] at hs
    exact False.elim (hs.not_ge ((P.gap_pos.le.trans (P.positive hg)).trans
      (P.score_bounds x).1))
  | succ n ih =>
    apply (P.seeds.finite_toSet.union (P.finite_step ih)).subset
    rintro x ⟨h, hx⟩
    cases h with
    | base hs => exact Or.inl hs
    | node i a ha h =>
      refine Or.inr (Set.mem_iUnion.mpr ⟨i, a, ⟨fun j => ⟨h j, ?_⟩, ha⟩, rfl⟩)
      rw [Nat.cast_succ] at hx
      linarith [P.edge i a ha h j]

theorem finite_low [Finite I] (A : ℝ) : (P.low A).Finite := by
  obtain ⟨n, hn⟩ := exists_nat_gt ((A+P.gap)/P.unitGain)
  rw [div_lt_iff₀ P.gain_pos] at hn
  apply (P.finite_score n).subset
  rintro x ⟨h, hx⟩
  exact ⟨h, by linarith [(P.score_bounds x).2, P.gain_pos]⟩

theorem finite_frontier [Finite I] (A : ℝ) : (P.frontier A).Finite :=
  (P.seeds.finite_toSet.union (P.finite_step (P.finite_low A))).sdiff

theorem frontier_high {A : ℝ} {x : X} (hx : x ∈ P.frontier A) :
    P.Generated x ∧ A ≤ P.ord x := by
  have h : P.Generated x := by
    rcases hx.1 with h | h
    · exact .base h
    · obtain ⟨i,a,⟨ha,hb⟩,rfl⟩ := Set.mem_iUnion.mp h
      exact .node i a hb (fun j => (ha j).1)
  exact ⟨h, le_of_not_gt fun hh => hx.2 ⟨h, hh⟩⟩


/-- Directed dependence is on the actual output labels of admissible rules.
All inputs must already lie below the target. -/
def follows (A : ℝ) (x y : X) : Prop :=
  ∃ i, ∃ a : Fin (P.arity i) → X, P.allowed i a ∧
    (∀ j, a j ∈ P.low A) ∧ (∃ j, a j = x) ∧ P.rule i a = y

theorem next_score {A : ℝ} {x y : X} (h : P.follows A x y) :
    P.score x < P.score y ∧ y ∈ P.low A ∪ P.frontier A := by
  obtain ⟨i,a,ha,hl,⟨j,rfl⟩,rfl⟩ := h
  refine ⟨lt_of_lt_of_le (lt_add_of_pos_right _ P.gain_pos)
    (P.edge i a ha (fun t => (hl t).1) j), ?_⟩
  by_cases hb : P.rule i a ∈ P.low A
  · exact Or.inl hb
  · exact Or.inr ⟨Or.inr (Set.mem_iUnion.mpr ⟨i,a,⟨hl,ha⟩,rfl⟩), hb⟩

/-- One correction at a time. No ordering of weights, distinctness of
orders or global termination is assumed. Coefficients are read anew. -/
structure Solver (A : ℝ) (U : Type*) where
  initial : U
  residual : U → X → ℂ
  correct : U → X → ℂ → U
  support : ∀ y, residual initial y ≠ 0 → y ∈ P.seeds
  diagonal : ∀ u x, x ∈ P.low A → ∀ b, residual (correct u x b) x = residual u x - b
  spill : ∀ u x, x ∈ P.low A → ∀ b y, y ≠ x →
    residual (correct u x b) y ≠ residual u y → P.follows A x y

variable {U : Type*} {A : ℝ}

/-- The witness is reachable by precisely one correction per low label. -/
inductive Run (S : P.Solver A U) : ℕ → U → Prop
| init : Run S 0 S.initial
| apply {n u} (h : Run S n u) (x : X) (hx : x ∈ P.low A) :
    Run S (n+1) (S.correct u x (S.residual u x))

theorem sweep (S : P.Solver A U) (t : Finset X) (ht : ∀ x ∈ t, x ∈ P.low A) :
    ∃ u, P.Run S t.card u ∧ (∀ x ∈ t, S.residual u x = 0) ∧
      ∀ y, S.residual u y ≠ 0 → y ∈ P.low A ∪ P.frontier A := by
  classical
  induction t using Finset.induction_on_max_value P.score with
  | empty =>
    refine ⟨S.initial,.init,by simp,fun y hy => ?_⟩
    by_cases h : y ∈ P.low A
    · exact Or.inl h
    · exact Or.inr ⟨Or.inl (S.support _ hy),h⟩
  | insert x t hxt hmax ih =>
    obtain ⟨u,hu,hzero,hs⟩ := ih (fun y hy => ht _ (Finset.mem_insert_of_mem hy))
    have hx := ht _ (Finset.mem_insert_self _ _)
    let b := S.residual u x
    rw [Finset.card_insert_of_notMem hxt]
    refine ⟨S.correct u x b, .apply hu x hx, ?_, ?_⟩
    · intro y hy
      rcases Finset.mem_insert.mp hy with rfl | hy
      · exact (S.diagonal u _ hx _).trans (sub_self _)
      · have hn : y ≠ x := fun e => hxt (e ▸ hy)
        have he : S.residual (S.correct u x b) y = S.residual u y := by
          by_contra hc
          exact (hmax _ hy).not_gt (P.next_score (S.spill u _ hx b _ hn hc)).1
        exact he.trans (hzero _ hy)
    · intro y hy
      by_cases h : y = x
      · exact Or.inl (h.symm ▸ hx)
      by_cases he : S.residual (S.correct u x b) y = S.residual u y
      · exact hs _ (he ▸ hy)
      · exact (P.next_score (S.spill u x hx b y h he)).2

theorem terminate [Finite I] (S : P.Solver A U) :
    ∃ u, P.Run S (P.finite_low A).toFinset.card u ∧
      ∀ y, S.residual u y ≠ 0 → y ∈ P.frontier A ∧ A ≤ P.ord y := by
  obtain ⟨u,hu,hz,hs⟩ := P.sweep S (P.finite_low A).toFinset
    (fun _ hx => by simpa using hx)
  refine ⟨u,hu,fun y hy => ?_⟩
  have hf := (hs y hy).resolve_left fun hl => hy (hz y (by simpa using hl))
  exact ⟨hf,(P.frontier_high hf).2⟩

#print axioms HBL.V7.Item40.inner_product
#print axioms HBL.V7.Item40.nonlinear_gain
#print axioms finite_step
#print axioms edge
#print axioms finite_low
#print axioms finite_frontier
#print axioms frontier_high
#print axioms sweep
#print axioms terminate

end System
end HBL.V7.Item40
