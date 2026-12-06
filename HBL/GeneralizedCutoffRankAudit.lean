import Mathlib.Tactic
import Mathlib.Analysis.InnerProductSpace.Basic

noncomputable section
open scoped BigOperators
namespace HBL.GeneralizedCutoffRankAudit

/-- Falling factorial expression for the manuscript generalized binomial
coefficient, for the nonlogarithmic branch. -/
def nonlogCoeff (alpha : ℝ) (n : ℕ) : ℝ :=
  (∏ j ∈ Finset.range (2*n+1), (alpha-1-(j:ℝ))) /
    ((Nat.factorial (2*n+1) : ℕ) : ℝ) / (alpha-1)

theorem alpha_two_coeff_zero (n : ℕ) (hn : 1 ≤ n) :
    nonlogCoeff 2 n = 0 := by
  have hmem : (1:ℕ) ∈ Finset.range (2*n+1) := by
    apply Finset.mem_range.mpr
    omega
  have hp : (∏ j ∈ Finset.range (2*n+1), ((2:ℝ)-1-(j:ℝ))) = 0 :=
    Finset.prod_eq_zero hmem (by norm_num)
  unfold nonlogCoeff
  rw [hp]
  simp

theorem alpha_two_coeff_zero_order : nonlogCoeff 2 0 = 1 := by
  norm_num [nonlogCoeff, Finset.prod_range_succ]

/-- Exact alpha=2 angular expression in the separated positive region,
obtained directly from the nonlogarithmic closed form. -/
theorem alpha_two_angular_separated (M m : ℝ)
    (hm : 0 < m) (h : m < M) :
    (2*Real.pi)/(M*m)*((M+m)-|M-m|) = 4*Real.pi/M := by
  have hM : 0 < M := hm.trans h
  rw [abs_of_nonneg (sub_nonneg.mpr h.le)]
  field_simp [hm.ne',hM.ne']
  <;> ring

theorem alpha_two_outer_factor_zero (n : ℕ) (hn : 1 ≤ n)
    (kappa r w : ℝ) :
    4*Real.pi*5*kappa*nonlogCoeff 2 n*r^(-(2*n:ℕ):ℝ)*w^4 = 0 := by
  rw [alpha_two_coeff_zero n hn]
  simp

theorem zero_rankOne {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (b : E) : InnerProductSpace.rankOne ℝ (0:E) b = 0 := by
  apply ContinuousLinearMap.ext
  intro x
  simp [InnerProductSpace.rankOne_apply]

#print axioms alpha_two_coeff_zero
#print axioms alpha_two_coeff_zero_order
#print axioms alpha_two_angular_separated
#print axioms alpha_two_outer_factor_zero
#print axioms zero_rankOne
end HBL.GeneralizedCutoffRankAudit
