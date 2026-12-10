module
public import HBL.V7.Original40Filtration
public import Mathlib.Logic.Function.Basic

/-!
Construction of the correction step from coefficient rules, without an
assumption of a solver, an elimination order, or a finite low-order list.
Distinct rows with the same output add at that output.
-/
@[expose] public section
noncomputable section
open Set
open scoped Classical
namespace HBL.V7.Item40.System

variable {X I : Type*} [Finite I] (P : System X I) (A : ℝ)

abbrev Row := Σ i, Fin (P.arity i) → X

def rows : Set P.Row :=
  ⋃ i, Sigma.mk i '' {a | (∀ j, a j ∈ P.low A) ∧ P.allowed i a}

theorem finite_rows : (P.rows A).Finite := by
  refine Set.finite_iUnion fun i => Set.Finite.image _ ?_
  have h : {a : Fin (P.arity i) → X | ∀ j, a j ∈ P.low A}.Finite :=
    Set.Finite.pi' (t := fun _ => P.low A) fun _ => P.finite_low A
  exact h.subset fun _ ha => ha.1

theorem row_edge {r : P.Row} (hr : r ∈ (P.finite_rows A).toFinset)
    (j : Fin (P.arity r.1)) : P.follows A (r.2 j) (P.rule r.1 r.2) := by
  have hm : r ∈ P.rows A := by simpa using hr
  obtain ⟨i,a,⟨hl,ha⟩,rfl⟩ := Set.mem_iUnion.mp hm
  exact ⟨i,a,ha,hl,⟨j,rfl⟩,rfl⟩

/-- A row may use products and complex conjugates. It can depend on the
ordered input labels as well as their values. -/
structure Coefficients where
  seed : X → ℂ
  seed_support : ∀ x, seed x ≠ 0 → x ∈ P.seeds
  diag : X → ℂ
  diag_ne : ∀ x, diag x ≠ 0
  B : (r : P.Row) → (Fin (P.arity r.1) → ℂ) → ℂ
  zero : ∀ r, B r 0 = 0

variable (C : P.Coefficients)

def source (c : X → ℂ) (x : X) : ℂ :=
  C.seed x + ∑ r ∈ (P.finite_rows A).toFinset,
    if P.rule r.1 r.2 = x then C.B r (fun j => c (r.2 j)) else 0

def equation (c : X → ℂ) (x : X) : ℂ :=
  P.source A C c x - C.diag x * c x

theorem source_agree (u v : X → ℂ) (y : X)
    (h : ∀ x, P.follows A x y → u x = v x) :
    P.source A C u y = P.source A C v y := by
  unfold source
  congr 1
  refine Finset.sum_congr rfl fun r hr => ?_
  by_cases he : P.rule r.1 r.2 = y
  · rw [ite_eq_left_iff.mpr (fun hn => (hn he).elim)]
    simp only [he, ite_true]
    exact congrArg (C.B r) (funext fun j => h _ (he ▸ P.row_edge A hr j))
  · simp only [ite_eq_right he]

def correction : P.Solver A (X → ℂ) where
  initial := 0
  residual := P.equation A C
  correct u x b := Function.update u x (u x + b / C.diag x)
  support := by
    intro y h
    apply C.seed_support
    have hz (r : P.Row) : C.B r (fun _ => 0) = 0 := C.zero r
    simpa [equation, source, hz] using h
  diagonal := by
    intro u x _ b
    let v := Function.update u x (u x + b / C.diag x)
    have he : P.source A C v x = P.source A C u x := by
      apply P.source_agree
      intro y hy
      have hn : y ≠ x := fun hh => (P.next_score hy).1.ne (congrArg P.score hh)
      exact Function.update_of_ne hn _ _
    change P.source A C v x - C.diag x * v x = _
    have hv : v x = u x + b / C.diag x := Function.update_self _ _ _
    rw [he, hv, mul_add, mul_div_cancel₀ _ (C.diag_ne x)]
    unfold equation
    ring
  spill := by
    intro u x _ b y hn hc
    by_contra hf
    apply hc
    unfold equation
    rw [Function.update_of_ne hn]
    congr 1
    apply P.source_agree
    intro z hz
    have hn' : z ≠ x := fun hh => hf (hh ▸ hz)
    exact Function.update_of_ne hn' _ _

theorem unique_low (u v : X → ℂ)
    (hu : ∀ x ∈ P.low A, P.equation A C u x = 0)
    (hv : ∀ x ∈ P.low A, P.equation A C v x = 0) :
    ∀ x ∈ P.low A, u x = v x := by
  intro x hx
  by_contra h
  let t := (P.finite_low A).toFinset.filter fun y => u y ≠ v y
  have hne : t.Nonempty := ⟨x,Finset.mem_filter.mpr ⟨by simpa using hx,h⟩⟩
  obtain ⟨y,hy,hm⟩ := Finset.exists_min_image t P.score hne
  obtain ⟨hy',hn⟩ := Finset.mem_filter.mp hy
  have hly : y ∈ P.low A := by simpa using hy'
  have he : P.source A C u y = P.source A C v y := by
    apply P.source_agree
    intro z hz
    by_contra hh
    have hlz : z ∈ P.low A := by
      obtain ⟨_,_,_,hl,⟨j,rfl⟩,_⟩ := hz
      exact hl j
    exact (P.next_score hz).1.not_ge (hm z (Finset.mem_filter.mpr ⟨by simpa using hlz,hh⟩))
  apply hn
  apply mul_left_cancel₀ (C.diag_ne y)
  exact (sub_eq_zero.mp (hu y hly)).symm.trans (he.trans (sub_eq_zero.mp (hv y hly)))

theorem coefficient_elimination {ν : ℝ} (hν : 1 < ν)
    (R : X → ℂ → ℝ → ℝ → ℂ)
    (hR : ∀ x ∈ P.frontier A, ∀ b : ℂ, b ≠ 0 → Term ν (P.ord x) (R x b)) :
    (P.low A).Finite ∧ (P.rows A).Finite ∧ (P.frontier A).Finite ∧
    ∃ u, P.Run (P.correction A C) (P.finite_low A).toFinset.card u ∧
      (∀ x ∈ P.low A, P.equation A C u x = 0) ∧
      (∀ v, (∀ x ∈ P.low A, P.equation A C v x = 0) → ∀ x ∈ P.low A, v x = u x) ∧
      (∀ x, P.equation A C u x ≠ 0 → x ∈ P.frontier A ∧ A ≤ P.ord x) ∧
      ∀ ε : ℝ, 0 < ε → controlled (P.assemble (P.correction A C) R u) (-A+ε) := by
  obtain ⟨hl,hf,u,hu,he,hh,hb⟩ := P.original40_staged hν (P.correction A C) R hR
  have hi (x : X) (h : P.equation A C u x ≠ 0) : x ∈ P.frontier A ∧ A ≤ P.ord x := by
    have hx := (he x).mpr h
    exact ⟨by simpa using (Finset.mem_filter.mp hx).1,hh x hx⟩
  have hz : ∀ x ∈ P.low A, P.equation A C u x = 0 := by
    intro x hx
    by_contra hn
    exact hx.2.not_ge (hi x hn).2
  exact ⟨hl,P.finite_rows A,hf,u,hu,hz,fun v hv => P.unique_low A C v u hv hz,hi,hb⟩

#print axioms finite_rows
#print axioms correction
#print axioms unique_low
#print axioms coefficient_elimination
end HBL.V7.Item40.System
