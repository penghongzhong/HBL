import HBL.GeneralizedCutoffClassification
import Mathlib.Tactic

noncomputable section
open scoped BigOperators
namespace HBL.GeneralizedMultipoleBounds
open HBL.GeneralizedCutoffRankAudit HBL.GeneralizedCutoffClassification

def ratio (alpha : ℝ) (n : ℕ) : ℝ :=
  (alpha-2*(n:ℝ)-2)*(alpha-2*(n:ℝ)-3) /
    ((2*(n:ℝ)+2)*(2*(n:ℝ)+3))

theorem nonlog_recurrence (alpha : ℝ) (n : ℕ) (ha : alpha ≠ 1) :
    nonlogCoeff alpha (n+1) = nonlogCoeff alpha n * ratio alpha n := by
  unfold nonlogCoeff ratio
  rw [show 2*(n+1)+1 = (2*n+1)+1+1 by omega,
    Finset.prod_range_succ (n := (2*n+1)+1),
    Finset.prod_range_succ (n := 2*n+1),
    Nat.factorial_succ ((2*n+1)+1),
    Nat.factorial_succ (2*n+1)]
  push_cast
  have hfact : (Nat.factorial (2*n+1):ℝ) ≠ 0 := by
    exact_mod_cast Nat.factorial_ne_zero (2*n+1)
  have h1 : alpha-1 ≠ 0 := sub_ne_zero.mpr ha
  have h2 : 2*(n:ℝ)+2 ≠ 0 := by positivity
  have h3 : 2*(n:ℝ)+3 ≠ 0 := by positivity
  field_simp [hfact,h1,h2,h3]; ring

theorem coeff_recurrence (alpha : ℝ) (n : ℕ) :
    coeff alpha (n+1) = coeff alpha n * ratio alpha n := by
  by_cases h : alpha = 1
  · subst alpha
    simp only [coeff,ite_true,ratio,Nat.cast_add,Nat.cast_one]
    have h1 : 2*(n:ℝ)+1 ≠ 0 := by positivity
    have h2 : 2*(n:ℝ)+2 ≠ 0 := by positivity
    have h3 : 2*(n:ℝ)+3 ≠ 0 := by positivity
    field_simp [h1,h2,h3] <;> ring
  · simpa only [coeff,ite_eq_right h] using nonlog_recurrence alpha n h

theorem abs_ratio_le_one (alpha : ℝ) (n : ℕ)
    (ha : 0 < alpha) (hb : alpha < 3) : |ratio alpha n| ≤ 1 := by
  have hn : (0:ℝ) ≤ n := Nat.cast_nonneg n
  have h2 : 0 < 2*(n:ℝ)+2 := by positivity
  have h3 : 0 < 2*(n:ℝ)+3 := by positivity
  have ha2 : |alpha-2*(n:ℝ)-2| ≤ 2*(n:ℝ)+2 :=
    abs_le.mpr ⟨by linarith,by linarith⟩
  have ha3 : |alpha-2*(n:ℝ)-3| ≤ 2*(n:ℝ)+3 :=
    abs_le.mpr ⟨by linarith,by linarith⟩
  unfold ratio
  rw [abs_div,abs_mul,abs_of_pos (mul_pos h2 h3)]
  apply (div_le_iff₀ (mul_pos h2 h3)).2
  rw [one_mul]
  exact mul_le_mul ha2 ha3 (abs_nonneg _) h2.le

theorem coeff_abs_le_one (alpha : ℝ) (n : ℕ)
    (ha : 0 < alpha) (hb : alpha < 3) : |coeff alpha n| ≤ 1 := by
  induction n with
  | zero => simp [coeff_zero_order]
  | succ n ih =>
    rw [coeff_recurrence,abs_mul]
    calc
      _ ≤ |coeff alpha n| * 1 :=
        mul_le_mul_of_nonneg_left (abs_ratio_le_one alpha n ha hb) (abs_nonneg _)
      _ ≤ 1 := by simpa only [mul_one] using ih

theorem coeff_tail_term_bound (alpha : ℝ) (N j : ℕ) (t : ℝ)
    (ha : 0 < alpha) (hb : alpha < 3) :
    |coeff alpha (N+1+j) * t^(2*(N+1+j))| ≤
      |t|^(2*N+2) * (|t|^2)^j := by
  rw [abs_mul,abs_pow]
  calc
    _ ≤ 1 * |t|^(2*(N+1+j)) :=
      mul_le_mul_of_nonneg_right (coeff_abs_le_one alpha _ ha hb) (pow_nonneg (abs_nonneg _) _)
    _ = _ := by
      rw [one_mul,show 2*(N+1+j) = (2*N+2)+2*j by omega,pow_add,pow_mul]

#print axioms nonlog_recurrence
#print axioms coeff_recurrence
#print axioms abs_ratio_le_one
#print axioms coeff_abs_le_one
#print axioms coeff_tail_term_bound
end HBL.GeneralizedMultipoleBounds
