import HBL.V7.MultipoleRatioRemainder
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Tactic

/-!
The even extension of the actual logarithmic remainder through zero ratio.
No derivative of a merely one-sided bound is used.
-/
noncomputable section
open Set Filter Topology
namespace HBL.V7.EulerTail
open HBL.V7.Multipole

theorem term_norm_abs (N j l k : ℕ) (z : ℝ) :
    ‖term N j l z k‖ = ‖term N j l |z| k‖ := by
  dsimp only [term]
  simp only [norm_mul,norm_pow,Real.norm_eq_abs,abs_abs]

theorem derivativeTerm_norm_abs (N j l k : ℕ) (z : ℝ) :
    ‖derivativeTerm N j l k z‖ = ‖derivativeTerm N j l k |z|‖ := by
  dsimp only [derivativeTerm]
  simp only [norm_mul,norm_pow,Real.norm_eq_abs,abs_abs]

theorem tailSeries_hasDerivAt_abs (N j l : ℕ) (z : ℝ) (hz : |z| < 1) :
    HasDerivAt (tailSeries N j l) (∑' k,derivativeTerm N j l k z) z := by
  let θ := (1+|z|)/2
  have hθ : 0 < θ := by dsimp [θ]; linarith [abs_nonneg z]
  have hθ1 : θ < 1 := by dsimp [θ]; linarith
  have hzθ : |z| < θ := by dsimp [θ]; linarith
  have hu := weight_summable N (j+l+1) θ hθ hθ1
  have hzs : z ∈ Ioo (-θ) θ := abs_lt.mp hzθ
  have hsum : Summable (fun k : ℕ => term N j l 0 k) := by
    have he : (fun k : ℕ => term N j l 0 k) = fun _ => (0:ℝ) := by
      funext k
      unfold term
      have hp : 2*nIndex N k ≠ 0 := by unfold nIndex; omega
      simp [zero_pow hp]
    rw [he]
    exact summable_zero
  unfold tailSeries
  refine hasDerivAt_tsum_of_isPreconnected (u := weight N (j+l+1) θ)
    (t := Ioo (-θ) θ) (y₀ := 0) hu isOpen_Ioo isPreconnected_Ioo
    (fun k y _ => term_hasDerivAt N j l k y) ?_ ?_ hsum hzs
  · intro k y hy
    rw [derivativeTerm_norm_abs]
    exact derivativeTerm_bound N j l k |y| θ hθ hθ1 (abs_nonneg y)
      (abs_lt.mpr hy).le
  · exact ⟨by linarith, hθ⟩

theorem shifted_tail_identity_abs (N : ℕ) (z : ℝ) (hz : |z| < 1) :
    actualRemainder N z = tailSeries N 0 0 z := by
  by_cases h0 : z = 0
  · subst z
    exact shifted_tail_identity_nonneg N 0 le_rfl zero_lt_one
  · have h := normalized_series z hz h0
    have hsum := h.summable.sum_add_tsum_nat_add (N+1)
    rw [h.tsum_eq] at hsum
    have he : (∑' k : ℕ, coeff (k+(N+1))*z^(2*(k+(N+1)))) =
        tailSeries N 0 0 z := by
      unfold tailSeries
      apply tsum_congr
      intro k
      unfold term coeff nIndex
      rw [show k+(N+1)=N+1+k by omega]
      simp
    change partialSum N z + (∑' k : ℕ, coeff (k+(N+1))*z^(2*(k+(N+1)))) =
      Real.log ((1+z)/(1-z))/(2*z) at hsum
    rw [he] at hsum
    unfold actualRemainder normalizedRow
    rw [ite_eq_right h0]
    linarith

theorem derivativeTerm_zero (N j l k : ℕ) : derivativeTerm N j l k 0 = 0 := by
  unfold derivativeTerm
  have hp : 2*nIndex N k-1 ≠ 0 := by unfold nIndex; omega
  simp [zero_pow hp]

theorem remainder_hasDerivAt_zero (N : ℕ) :
    HasDerivAt (actualRemainder N) 0 0 := by
  have h := tailSeries_hasDerivAt_abs N 0 0 0 (by norm_num)
  simp_rw [derivativeTerm_zero,tsum_zero] at h
  apply h.congr_of_eventuallyEq
  have hn : Ioo (-1:ℝ) 1 ∈ nhds (0:ℝ) :=
    isOpen_Ioo.mem_nhds (by norm_num)
  filter_upwards [hn] with x hx
  exact shifted_tail_identity_abs N x (abs_lt.mpr hx)

#print axioms term_norm_abs
#print axioms tailSeries_hasDerivAt_abs
#print axioms shifted_tail_identity_abs
#print axioms remainder_hasDerivAt_zero
end HBL.V7.EulerTail
