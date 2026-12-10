module
public import HBL.V7.Original44Diagonal
public import Mathlib.Data.Finset.Max

/-! Actual four-inside, three-outside product rows and their dependencies.
The group key has independent phase and temporal oscillation entries. -/
@[expose] public section
noncomputable section
open scoped Classical ComplexConjugate
namespace HBL.V7.Item44

abbrev Table := Slot → Row

def seven (R : Row → Row) (u : Fin 7 → Row) (r : ℝ) : ℂ :=
  R (fun y => u 0 y * conj (u 1 y) * u 2 y * conj (u 3 y)) r *
    (u 4 r * conj (u 5 r) * u 6 r)

/-- One factor is either a frozen row (possibly the weight-zero background)
or a free grouped coefficient. -/
inductive Factor where
  | fixed (w : ℝ) (g : Row)
  | free (x : Slot)

def Factor.wt : Factor → ℝ
  | .fixed w _ => w
  | .free x => x.w

def Factor.read (u : Table) : Factor → Row
  | .fixed _ g => g
  | .free x => u x

structure Hartree (S : Finset Slot) (x : Slot) where
  inputs : Fin 7 → Factor
  nonneg : ∀ i, 0 ≤ (inputs i).wt
  supported : ∀ i y, inputs i = .free y → y ∈ S
  offset : ℝ
  coeff : Row → Row
  balance : (∑ i, (inputs i).wt) + offset = x.w - x.drop
  progress : -x.drop < offset

structure Lower (S : Finset Slot) (x : Slot) where
  y : Slot
  mem : y ∈ S
  d : ℝ
  block : d = 0 ∨ d = 1
  lower : d < x.drop
  balance : y.w - d = x.w - x.drop
  coeff : Row → Row

variable {S : Finset Slot} {x : Slot}

def Hartree.eval (H : Hartree S x) (u : Table) : Row :=
  seven H.coeff (fun i => (H.inputs i).read u)

theorem Hartree.less (H : Hartree S x) (i : Fin 7) {y : Slot}
    (he : H.inputs i = .free y) : y.w < x.w := by
  have h := Finset.single_le_sum (s := Finset.univ)
    (f := fun j => (H.inputs j).wt) (fun j _ => H.nonneg j) (Finset.mem_univ i)
  rw [he,Factor.wt] at h
  linarith [H.balance,H.progress]

theorem Hartree.congr (H : Hartree S x) (u v : Table)
    (h : ∀ y ∈ S, y.rank < x.rank → u y = v y) : H.eval u = H.eval v := by
  apply congrArg (seven H.coeff)
  funext i
  cases he : H.inputs i with
  | fixed => rfl
  | free y => exact h _ (H.supported i y he) (Slot.earlier (H.less i he))

/-- All terms with the same output are added, including terms with equal
weights from different frequency decompositions. -/
structure System (S : Finset Slot) where
  pos : ∀ x ∈ S, 0 < x.w
  γ : ℝ
  pole : Slot → Row → Row
  trace : Slot → ℂ
  prescribed : Table
  m : Slot → ℕ
  unary : ∀ x, Fin (m x) → Lower S x
  n : Slot → ℕ
  hartree : ∀ x, Fin (n x) → Hartree S x

namespace System
variable (P : System S)

def upper (S : Finset Slot) (u : Table) (x : Slot) : Row :=
  if x.k = 0 ∧ x.next ∈ S then fun r => (x.l+1:ℂ)*u x.next r else 0

def rhs (u : Table) (x : Slot) : Row :=
  P.prescribed x + (∑ j, (P.unary x j).coeff (u (P.unary x j).y)) +
    (∑ j, (P.hartree x j).eval u) + upper S u x

theorem rhs_congr (u v : Table) (x : Slot)
    (h : ∀ y ∈ S, y.rank < x.rank → u y = v y) :
    P.rhs u x = P.rhs v x := by
  have hu : upper S u x = upper S v x := by
    unfold upper
    split
    · rename_i he; rw [h x.next he.2 x.next_lt]
    · rfl
  unfold rhs
  rw [hu]
  congr 2
  · congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    let L := P.unary x j
    have ht : L.y.w < x.w := by linarith [L.balance,L.lower]
    exact congrArg L.coeff (h L.y L.mem (Slot.earlier ht))
  · exact Finset.sum_congr rfl fun j _ => (P.hartree x j).congr u v h

def solved (u : Table) (x : Slot) :=
  x.answer P.γ (P.pole x (P.rhs u x)) (P.trace x) (P.rhs u x) (u x)

def valid : Prop :=
  ∀ x ∈ S, x.k = -1 → ∀ u : Table, (∀ y ∈ S, y.rank < x.rank → P.solved u y) →
    Source (x.a P.γ) (P.pole x (P.rhs u x)) (P.rhs u x)

theorem solved_congr (u v : Table) (x : Slot) (he : u x = v x)
    (h : ∀ y ∈ S, y.rank < x.rank → u y = v y) :
    P.solved u x ↔ P.solved v x := by
  unfold solved
  rw [P.rhs_congr u v x h,he]

#print axioms HBL.V7.Item44.Hartree.less
#print axioms rhs_congr
#print axioms solved_congr

end System
end HBL.V7.Item44
