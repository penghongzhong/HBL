module
public import HBL.V7.Original44Euler
public import Mathlib.Data.Prod.Lex

/-! Group temporal powers by real weight and independent temporal log frequency.
The latter allows endpoint contributions with phases different from k Φ. -/
@[expose] public section
noncomputable section
open Complex Filter
open scoped Topology
namespace HBL.V7.Item44

structure Slot where
  w : ℝ
  k : ℤ
  σ : ℝ
  l : ℕ

namespace Slot
def z (x : Slot) : ℂ := x.w + I*x.σ
def a (x : Slot) (γ : ℝ) := x.z+3/2+2*I*γ
def drop (x : Slot) : ℝ := if x.k = 0 ∨ x.k = -1 then 1 else 2
def rank (x : Slot) : ℝ ×ₗ ℕᵒᵈ := toLex (x.w,OrderDual.toDual x.l)
def next (x : Slot) : Slot := {x with l := x.l+1}

theorem earlier {x y : Slot} (h : y.w < x.w) : y.rank < x.rank :=
  Prod.Lex.toLex_lt_toLex.mpr (.inl h)

theorem next_lt (x : Slot) : x.next.rank < x.rank :=
  Prod.Lex.toLex_lt_toLex.mpr (.inr ⟨rfl,Nat.lt_succ_self _⟩)

theorem z_ne {x : Slot} (h : 0 < x.w) : x.z ≠ 0 := by
  intro h0
  have hx := congrArg Complex.re h0
  simp [z] at hx
  exact h.ne' hx

def wave (x : Slot) (g : Row) (γ T t r : ℝ) :=
  factor (I*x.σ) (T-t) * atom g x.l x.w x.k γ T t r

set_option maxHeartbeats 700000 in
theorem wave_action (x : Slot) {g : Row} (hg : C2 g) (γ T t : ℝ)
    {r : ℝ} (ht : 0 < T-t) (hr : 0 < r) :
    let τ := T-t
    let Z := L τ r
    let f := x.wave g γ T
    I * deriv (fun v => f v r) t + deriv (deriv (f t)) r + 2/(r:ℂ) * deriv (f t) r =
      factor (I*x.σ) τ * output (carrier x.w x.k γ τ r) x.z x.k γ τ r (Z^x.l)
        (lp x.l Z) (lpp x.l Z) (g r) (deriv g r) (deriv (deriv g) r) := by
  let a := I*(x.σ:ℂ)
  let f := atom g x.l x.w x.k γ T
  let b := factor a (T-t)
  have hd : HasDerivAt (fun v => factor a (T-v)) (-(b*(a/(T-t:ℝ)))) t := by
    simpa only [Function.comp_def,Complex.real_smul,Complex.ofReal_neg,Complex.ofReal_one,
      neg_one_mul] using! (factor_deriv a ht).scomp t ((hasDerivAt_id' t).const_sub T)
  have ht' : HasDerivAt (fun v => x.wave g γ T v r)
      (-(b*(a/(T-t:ℝ)))*f t r + b * deriv (fun v => f v r) t) t :=
    hd.mul (atom_t g x.l x.w x.k γ T t r ht).differentiableAt.hasDerivAt
  have hr' (y : ℝ) (hy : 0 < y) : HasDerivAt (x.wave g γ T t) (b*deriv (f t) y) y :=
    (atom_r hg x.l x.w x.k γ T t hy).1.differentiableAt.hasDerivAt.const_mul b
  have hh : HasDerivAt (deriv (x.wave g γ T t)) (b*deriv (deriv (f t)) r) r := by
    apply ((atom_r hg x.l x.w x.k γ T t hr).2.differentiableAt.hasDerivAt.const_mul b).congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds hr] with y hy using (hr' y hy).deriv
  dsimp only
  rw [ht'.deriv,hh.deriv,(hr' r hr).deriv]
  have hact := remote_action hg x.l x.w x.k γ T t ht hr
  dsimp only at hact
  have iden (u v w α β c : ℂ) (h : I*u+v+α*w=c) :
      I*(β+b*u)+b*v+α*(b*w) = b*c+I*β := by rw [← h]; ring
  rw [iden _ _ _ _ _ _ hact]
  rw [Complex.ofReal_intCast]
  unfold b a
  dsimp only [f,atom,logRow,output,transport,z]
  have hn := Complex.ofReal_ne_zero.mpr ht.ne'
  field_simp
  ring

#print axioms wave_action

end Slot
end HBL.V7.Item44
