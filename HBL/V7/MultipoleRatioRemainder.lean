import HBL.V7.MultipoleSeries
import HBL.V7.MultipoleEulerDerivative
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Tactic

/-!
Connect the shifted series to the actual logarithmic remainder, including
the regular zero-ratio value, and establish uniform summation and repeated
Euler differentiation on the ratio interval.
-/
noncomputable section
open Set Filter Topology
open scoped BigOperators
namespace HBL.V7.EulerTail
open HBL.V7.Multipole

def normalizedRow (z : ℝ) : ℝ :=
  if z = 0 then 1 else Real.log ((1+z)/(1-z))/(2*z)

def actualRemainder (N : ℕ) (z : ℝ) : ℝ :=
  normalizedRow z - partialSum N z

theorem shifted_tail_identity (N : ℕ) (z : ℝ) (hz : 0 < z) (hz1 : z < 1) :
    actualRemainder N z = tailSeries N 0 0 z := by
  have h := normalized_series z (by rwa [abs_of_pos hz]) hz.ne'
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
  rw [ite_eq_right hz.ne']
  linarith

theorem partialSum_zero (N : ℕ) : partialSum N 0 = 1 := by
  unfold partialSum
  rw [Finset.sum_eq_single 0]
  · norm_num [coeff]
  · intro b hb hbne
    have hpos : 2*b ≠ 0 := by omega
    simp [zero_pow hpos]
  · intro h
    exact (h (Finset.mem_range.mpr (Nat.zero_lt_succ N))).elim

theorem tailSeries_zero (N j l : ℕ) : tailSeries N j l 0 = 0 := by
  unfold tailSeries
  have h : (fun k : ℕ => term N j l 0 k) = fun _ => (0:ℝ) := by
    funext k
    unfold term
    have hp : 2*nIndex N k ≠ 0 := by unfold nIndex; omega
    simp [zero_pow hp]
  rw [h,tsum_zero]

theorem shifted_tail_identity_nonneg (N : ℕ) (z : ℝ)
    (hz : 0 ≤ z) (hz1 : z < 1) :
    actualRemainder N z = tailSeries N 0 0 z := by
  rcases hz.eq_or_lt with h | hp
  · subst z
    rw [tailSeries_zero,actualRemainder,normalizedRow,partialSum_zero]
    simp
  · exact shifted_tail_identity N z hp hz1

theorem uniform_tail_series (N j l : ℕ) (θ : ℝ)
    (hθ : 0 < θ) (hθ1 : θ < 1) :
    TendstoUniformlyOn (fun s : Finset ℕ => fun z : ℝ =>
      ∑ k ∈ s,term N j l z k) (tailSeries N j l) atTop (Icc 0 θ) := by
  have hsum := weight_summable N (j+l) θ hθ hθ1
  unfold tailSeries
  apply tendstoUniformlyOn_tsum hsum
  intro k z hz
  have hzpow : z^(2*N+2) ≤ 1 := pow_le_one₀ hz.1 (hz.2.trans hθ1.le)
  exact (term_bound N j l z θ hz.1 hz.2 k).trans
    (by simpa only [one_mul] using (mul_le_mul_of_nonneg_right hzpow
      (weight_nonneg N (j+l) θ hθ.le k)))

def iterRight : ℕ → (ℝ → ℝ) → (ℝ → ℝ)
  | 0, f => f
  | n+1, f => EulerRight (iterRight n f)

def iterLeft : ℕ → (ℝ → ℝ) → (ℝ → ℝ)
  | 0, f => f
  | n+1, f => EulerLeft (iterLeft n f)

theorem eulerRight_congr {f g : ℝ → ℝ}
    (h : EqOn f g (Ioo (0:ℝ) 1)) :
    EqOn (EulerRight f) (EulerRight g) (Ioo (0:ℝ) 1) := by
  intro z hz
  have he : f =ᶠ[nhds z] g := by
    filter_upwards [isOpen_Ioo.mem_nhds hz] with y hy
    exact h hy
  unfold EulerRight
  rw [he.deriv_eq]

theorem eulerLeft_congr {f g : ℝ → ℝ}
    (h : EqOn f g (Ioo (0:ℝ) 1)) :
    EqOn (EulerLeft f) (EulerLeft g) (Ioo (0:ℝ) 1) := by
  intro z hz
  have he : f =ᶠ[nhds z] g := by
    filter_upwards [isOpen_Ioo.mem_nhds hz] with y hy
    exact h hy
  unfold EulerLeft
  rw [h hz,he.deriv_eq]

theorem actual_iterRight (N l : ℕ) :
    EqOn (iterRight l (actualRemainder N)) (tailSeries N 0 l)
      (Ioo (0:ℝ) 1) := by
  induction l with
  | zero => intro z hz; exact shifted_tail_identity N z hz.1 hz.2
  | succ l ih =>
    intro z hz
    change EulerRight (iterRight l (actualRemainder N)) z = _
    exact (eulerRight_congr ih hz).trans (tail_euler_right N 0 l z hz.1 hz.2)

theorem actual_iterEuler (N j l : ℕ) :
    EqOn (iterLeft j (iterRight l (actualRemainder N))) (tailSeries N j l)
      (Ioo (0:ℝ) 1) := by
  induction j with
  | zero => exact actual_iterRight N l
  | succ j ih =>
    intro z hz
    change EulerLeft (iterLeft j (iterRight l (actualRemainder N))) z = _
    exact (eulerLeft_congr ih hz).trans (tail_euler_left N j l z hz.1 hz.2)

theorem actual_ratio_Euler_remainder_bound (N j l : ℕ) (θ : ℝ)
    (hθ : 0 < θ) (hθ1 : θ < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ z : ℝ, 0 < z → z ≤ θ →
      |iterLeft j (iterRight l (actualRemainder N)) z| ≤ C*z^(2*N+2) := by
  obtain ⟨C,hC,h⟩ := shiftedEulerTail_bound N j l θ hθ hθ1
  refine ⟨C,hC,?_⟩
  intro z hz hzθ
  rw [actual_iterEuler N j l ⟨hz,hzθ.trans_lt hθ1⟩]
  exact (h z hz.le hzθ).2

#print axioms shifted_tail_identity_nonneg
#print axioms uniform_tail_series
#print axioms actual_iterEuler
#print axioms actual_ratio_Euler_remainder_bound
end HBL.V7.EulerTail
