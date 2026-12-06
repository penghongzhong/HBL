import HBL.GeneralizedCutoffRankAudit
import Mathlib.Analysis.InnerProductSpace.Dual

noncomputable section
open scoped BigOperators
namespace HBL.GeneralizedCutoffClassification
open HBL.GeneralizedCutoffRankAudit

def coeff (alpha : ℝ) (n : ℕ) : ℝ :=
  if alpha = 1 then 1 / (2*(n:ℝ)+1) else nonlogCoeff alpha n

theorem nonlogCoeff_ne_zero (alpha : ℝ) (n : ℕ)
    (ha : alpha < 3) (h1 : alpha ≠ 1) (h2 : alpha ≠ 2) :
    nonlogCoeff alpha n ≠ 0 := by
  unfold nonlogCoeff
  apply div_ne_zero (div_ne_zero ?_ ?_) (sub_ne_zero.mpr h1)
  · apply Finset.prod_ne_zero_iff.mpr
    intro j _ hj
    by_cases hz : j = 0
    · subst j
      simp at hj
      exact h1 (by linarith)
    by_cases ho : j = 1
    · subst j
      norm_num at hj
      exact h2 (by linarith)
    have hnat : 2 ≤ j := by omega
    have hreal : (2:ℝ) ≤ (j:ℝ) := by exact_mod_cast hnat
    linarith
  · exact_mod_cast (Nat.factorial_ne_zero (2*n+1))

theorem coeff_zero_order (alpha : ℝ) : coeff alpha 0 = 1 := by
  by_cases h : alpha = 1
  · simp [coeff,h]
  · have h' : alpha - 1 ≠ 0 := sub_ne_zero.mpr h
    simp [coeff,h,nonlogCoeff,h']

theorem coeff_zero_iff (alpha : ℝ) (n : ℕ) (ha : alpha < 3)
    (hn : 1 ≤ n) : coeff alpha n = 0 ↔ alpha = 2 := by
  constructor
  · intro hz
    by_cases h1 : alpha = 1
    · have hd : 2*(n:ℝ)+1 ≠ 0 := by positivity
      have hh : coeff alpha n ≠ 0 := by
        simpa [coeff,h1] using (div_ne_zero (one_ne_zero : (1:ℝ) ≠ 0) hd)
      exact False.elim (hh hz)
    · by_contra h2
      exact (nonlogCoeff_ne_zero alpha n ha h1 h2) (by simpa [coeff,h1] using hz)
  · intro h
    subst alpha
    have h2 : (2:ℝ) ≠ 1 := by norm_num
    simpa [coeff,h2] using alpha_two_coeff_zero n hn

theorem rankOne_le_one {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (a b : E) :
    (InnerProductSpace.rankOne ℝ a b).rank ≤ 1 := by
  by_cases ha : a = 0
  · subst a
    rw [zero_rankOne]
    simp
  · by_cases hb : b = 0
    · subst b
      have hz : InnerProductSpace.rankOne ℝ a (0:E) = 0 := by
        ext x
        simp
      rw [hz]
      simp
    · rw [InnerProductSpace.rank_rankOne ha hb]

theorem rankOne_coeff_exact {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (alpha : ℝ) (n : ℕ) (a b : E)
    (ha : alpha < 3) (hn : 1 ≤ n) (hau : a ≠ 0) (hbu : b ≠ 0) :
    (InnerProductSpace.rankOne ℝ (coeff alpha n • a) b).rank =
      if alpha = 2 then 0 else 1 := by
  by_cases h : alpha = 2
  · have hc : coeff alpha n = 0 := (coeff_zero_iff alpha n ha hn).2 h
    rw [hc,zero_smul,zero_rankOne]
    simp [h]
  · have ht : (if alpha = 2 then (0 : Cardinal) else 1) = 1 := by simp [h]
    rw [ht]
    have hc : coeff alpha n ≠ 0 := fun hz => h ((coeff_zero_iff alpha n ha hn).1 hz)
    exact InnerProductSpace.rank_rankOne (smul_ne_zero hc hau) hbu

#print axioms nonlogCoeff_ne_zero
#print axioms coeff_zero_order
#print axioms coeff_zero_iff
#print axioms rankOne_le_one
#print axioms rankOne_coeff_exact
end HBL.GeneralizedCutoffClassification
