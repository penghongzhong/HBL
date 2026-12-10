import HBL.AffineTailCutoff
import Mathlib.Tactic

/-!
Scope check for v7, Proposition 40(iii).  The counterexample concerns the
literal closure under repeated multiplication by a moving cutoff, with
distinct cutoff profiles counted as distinct atoms at the same order.
It does not contradict a construction with bounded zero-cost depth, or a
filtration counting only exponent labels modulo cutoff decorations.
-/

noncomputable section
set_option autoImplicit false
open Set

namespace HBL.V7.Original40CutoffObstruction

open HBL.Modulation.AffineTail

def innerOrder (rho mu : ℝ) : ℝ := rho - (mu + 1 / 2) / 4

/-- The interior moving cutoff at R = s^(1/4). -/
def moving (s r : ℝ) : ℝ := 1 - cutoff (r / s ^ (1 / 4 : ℝ))

/-- A fixed positive-order monomial, with n+1 cutoff decorations. -/
def atom (n : ℕ) (s r : ℝ) : ℝ := s⁻¹ * moving s r ^ (n+1)

theorem moving_transition : 0 < moving 1 (3/2) ∧ moving 1 (3/2) < 1 := by
  have hp : 0 < cutoff (3/2) :=
    Real.smoothTransition.pos_of_pos (by norm_num : 0 < (3:ℝ)/2 - 1)
  have hl : cutoff (3/2) < 1 :=
    Real.smoothTransition.lt_one_of_lt_one (by norm_num : (3:ℝ)/2 - 1 < 1)
  simp only [moving, Real.one_rpow, div_one]
  constructor <;> linarith

theorem repeated_cutoff (n : ℕ) (s r : ℝ) :
    atom (n+1) s r = moving s r * atom n s r := by
  unfold atom
  rw [pow_succ (moving s r) (n+1)]
  ring

theorem distinct_decorations : Function.Injective atom := by
  intro m n h
  have he := congrFun (congrFun h 1) (3/2)
  simp only [atom, inv_one, one_mul] at he
  have hstep : m+1 = n+1 :=
    (pow_right_inj₀ moving_transition.1 moving_transition.2.ne).mp he
  exact Nat.succ.inj hstep

/-- They stay distinct on every late-time slab, not merely near s=1. -/
theorem distinct_on_every_tail (S : ℝ) {m n : ℕ}
    (h : ∀ s ≥ S, ∀ r > (0 : ℝ), atom m s r = atom n s r) : m = n := by
  let s := max S 1
  have hs : 0 < s := lt_of_lt_of_le zero_lt_one (le_max_right S 1)
  let a := s ^ (1 / 4 : ℝ)
  have ha : 0 < a := Real.rpow_pos_of_pos hs _
  have he := h s (le_max_left _ _) ((3/2)*a) (by positivity)
  have hcut : moving s ((3/2)*a) = moving 1 (3/2) := by
    unfold moving
    rw [Real.one_rpow, div_one]
    change 1 - cutoff ((3/2)*a/a) = _
    rw [mul_div_cancel_right₀ _ ha.ne']
  unfold atom at he
  rw [hcut] at he
  have hp := mul_left_cancel₀ (inv_ne_zero hs.ne') he
  have hstep : m+1 = n+1 :=
    (pow_right_inj₀ moving_transition.1 moving_transition.2.ne).mp hp
  exact Nat.succ.inj hstep

/-- If an atom family contains the seed and is closed under another cutoff,
it cannot be finite, although every displayed decorated seed carries the
same coordinates rho=1, mu=0 and hence has effective order 7/8 < 1. -/
theorem no_local_finiteness_under_unbounded_cutoff_closure
    (S : Set (ℝ → ℝ → ℝ)) (hseed : atom 0 ∈ S)
    (hclose : ∀ f ∈ S, (fun s r => moving s r * f s r) ∈ S) :
    innerOrder 1 0 = (7/8 : ℝ) ∧ innerOrder 1 0 < 1 ∧ S.Infinite := by
  have hs : Set.range atom ⊆ S := by
    rintro _ ⟨n, rfl⟩
    induction n with
    | zero => exact hseed
    | succ n ih =>
      have h : atom (n+1) = fun s r => moving s r * atom n s r := by
        funext s r
        exact repeated_cutoff n s r
      rw [h]
      exact hclose _ ih
  exact ⟨by norm_num [innerOrder], by norm_num [innerOrder],
    (Set.infinite_range_of_injective distinct_decorations).mono hs⟩

/-- The obstruction disappears for this particular family once the number
of cutoff operations is capped independently at each truncation level. -/
theorem finite_at_bounded_cutoff_depth (D : ℕ) :
    (atom '' Set.Iic D).Finite := (Set.finite_Iic D).image atom

#print axioms moving_transition
#print axioms repeated_cutoff
#print axioms distinct_decorations
#print axioms distinct_on_every_tail
#print axioms no_local_finiteness_under_unbounded_cutoff_closure
#print axioms finite_at_bounded_cutoff_depth

end HBL.V7.Original40CutoffObstruction
