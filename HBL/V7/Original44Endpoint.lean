module
public import HBL.V7.Original42Result
public import HBL.V7.Original44Physical

/-! The time factor carried by an endpoint moment and the offset test used by
the actual seven input recursion. The existence of the endpoint expansion
is not assumed in these identities of its individual monomials. -/
@[expose] public section
noncomputable section
open Complex
namespace HBL.V7.Item44

def shift (μ : ℝ) (m : ℕ) : ℝ := (μ+2*m+3)/2

/-- With the quadratic spatial exponential removed by the endpoint
integration, the original k-phase still contributes a temporal term. -/
theorem endpoint_frequency (w σ γ μ ξ : ℝ) (m : ℕ) (k : ℤ)
    {τ : ℝ} (ht : 0 < τ) :
    factor (I*σ) τ * carrier w k γ τ 0 *
        ((τ^(shift μ m):ℝ):ℂ) * factor (I*ξ) (Real.sqrt τ)
      = factor (I*((σ-2*(k:ℝ)*γ+ξ/2 : ℝ):ℂ)) τ *
        carrier (w+shift μ m) 0 γ τ 0 := by
  simp only [carrier,phase,factor,Real.rpow_add ht,Real.log_sqrt ht.le,
    zero_pow (by decide : 2 ≠ 0),zero_div,add_zero,Complex.ofReal_zero,
    mul_zero,zero_mul,exp_zero,mul_one,ofReal_mul]
  have h (a b c : ℂ) (u v : ℂ) :
      exp a * (u*exp b) * v * exp c = exp (a+b+c)*(u*v) := by
    rw [exp_add,exp_add]
    ring
  rw [h]
  congr 2
  push_cast
  ring

theorem shift_strict {μ : ℝ} (hm : -3 < μ) (m : ℕ) (x : Slot) :
    -x.drop < shift μ m := by
  have h : 0 ≤ (m:ℝ) := by positivity
  unfold Slot.drop shift
  split <;> linarith

variable {S : Finset Slot} {x : Slot}

/-- One actual source of the recursion. This constructs the progress
proof from local integrability of the monomial, before solving any row. -/
def endpointRow (v : Fin 7 → Factor)
    (hn : ∀ i, 0 ≤ (v i).wt) (hs : ∀ i y, v i = .free y → y ∈ S)
    (Q : Row → Row) {μ : ℝ} (hm : -3 < μ) (m : ℕ)
    (hb : (∑ i, (v i).wt) + shift μ m = x.w - x.drop) : Hartree S x where
  inputs := v
  nonneg := hn
  supported := hs
  offset := shift μ m
  coeff := Q
  balance := hb
  progress := shift_strict hm m x

theorem endpoint_lower (v : Fin 7 → Factor)
    (hn : ∀ i, 0 ≤ (v i).wt) (hs : ∀ i y, v i = .free y → y ∈ S)
    (Q : Row → Row) {μ : ℝ} (hm : -3 < μ) (m : ℕ)
    (hb : (∑ i, (v i).wt) + shift μ m = x.w - x.drop)
    (i : Fin 7) {y : Slot} (hy : v i = .free y) :
    y.rank < x.rank :=
  Slot.earlier ((endpointRow v hn hs Q hm m hb).less i hy)

#print axioms endpoint_frequency
#print axioms shift_strict
#print axioms endpoint_lower
end HBL.V7.Item44
