import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Tactic

/-!
Uniform majorants for all shifted Euler multipole coefficients.
The actual identification of these convergent series with repeated
Euler derivatives is to be established separately.
-/
noncomputable section
namespace HBL.V7.EulerTail

def weight (N J : ℕ) (θ : ℝ) (k : ℕ) : ℝ :=
  (2*((k+N+2 : ℕ):ℝ))^J * θ^(2*k)

theorem weight_nonneg (N J : ℕ) (θ : ℝ) (hθ : 0 ≤ θ) (k : ℕ) :
    0 ≤ weight N J θ k := by
  unfold weight
  positivity

set_option maxHeartbeats 1500000 in
theorem weight_summable (N J : ℕ) (θ : ℝ) (hθ : 0 < θ) (hθ1 : θ < 1) :
    Summable (weight N J θ) := by
  let q := θ^2
  have hq : 0 < q := by unfold q; positivity
  have hq1 : ‖q‖ < 1 := by
    rw [Real.norm_eq_abs,abs_of_pos hq]
    unfold q
    nlinarith
  have hb := summable_pow_mul_geometric_of_norm_lt_one J hq1
  have hs : Summable (fun k : ℕ => ((k+(N+2):ℕ):ℝ)^J*q^(k+(N+2))) :=
    (summable_nat_add_iff (N+2)).2 hb
  have h := hs.mul_left ((2:ℝ)^J/q^(N+2))
  apply h.congr
  intro k
  unfold weight q
  rw [show k+N+2 = k+(N+2) by omega, mul_pow,pow_add,← pow_mul]
  have hn : θ^(2*(N+2)) ≠ 0 := pow_ne_zero _ hθ.ne'
  field_simp [hθ.ne',hn]
  ring

def nIndex (N k : ℕ) : ℕ := N+1+k

def term (N j l : ℕ) (z : ℝ) (k : ℕ) : ℝ :=
  let n := (nIndex N k : ℝ)
  (1/(2*n+1)) * (-(2*n+2))^j * (2*n)^l * z^(2*nIndex N k)

theorem term_bound (N j l : ℕ) (z θ : ℝ)
    (hz : 0 ≤ z) (hzθ : z ≤ θ) (k : ℕ) :
    ‖term N j l z k‖ ≤ z^(2*N+2)*weight N (j+l) θ k := by
  let n := (nIndex N k : ℝ)
  have hn : 0 ≤ n := by unfold n; positivity
  have hp : 0 ≤ θ := hz.trans hzθ
  have hc : 0 ≤ 1/(2*n+1) := by positivity
  have hc1 : 1/(2*n+1) ≤ 1 := by
    rw [div_le_iff₀ (by positivity)]
    linarith
  have hj : 0 ≤ (2*n+2)^j := by positivity
  have hl : 0 ≤ (2*n)^l := by positivity
  have hsmall : (2*n)^l ≤ (2*n+2)^l :=
    pow_le_pow_left₀ (by positivity) (by linarith) _
  have hcoeff : (1/(2*n+1)) * (2*n+2)^j * (2*n)^l ≤
      (2*n+2)^(j+l) := by
    rw [pow_add]
    calc
      _ ≤ 1*(2*n+2)^j*(2*n)^l :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc1 hj) hl
      _ = (2*n+2)^j*(2*n)^l := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hsmall hj
  have hzpow : z^(2*nIndex N k) ≤ z^(2*N+2)*θ^(2*k) := by
    rw [show 2*nIndex N k = (2*N+2)+2*k by unfold nIndex; omega,pow_add]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hz hzθ _) (pow_nonneg hz _)
  unfold term weight
  change ‖(1/(2*n+1))*(-(2*n+2))^j*(2*n)^l*z^(2*nIndex N k)‖ ≤ _
  simp only [norm_mul,norm_pow,norm_neg,Real.norm_eq_abs,
    abs_of_nonneg hc,abs_of_nonneg (by positivity : 0 ≤ 2*n+2),
    abs_of_nonneg hn,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2),abs_of_nonneg hz]
  have he : 2*n+2 = 2*((k+N+2:ℕ):ℝ) := by
    unfold n nIndex
    push_cast
    ring
  calc
    _ ≤ (2*n+2)^(j+l)*(z^(2*N+2)*θ^(2*k)) :=
      mul_le_mul hcoeff hzpow (by positivity) (by positivity)
    _ = z^(2*N+2)*((2*((k+N+2:ℕ):ℝ))^(j+l)*θ^(2*k)) := by
      rw [he]
      ring

theorem shiftedEulerTail_bound (N j l : ℕ) (θ : ℝ)
    (hθ : 0 < θ) (hθ1 : θ < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ z : ℝ, 0 ≤ z → z ≤ θ →
      Summable (fun k => ‖term N j l z k‖) ∧
      |∑' k, term N j l z k| ≤ C*z^(2*N+2) := by
  let w := weight N (j+l) θ
  have hw : Summable w := weight_summable N (j+l) θ hθ hθ1
  have hwn : 0 ≤ ∑' k,w k := tsum_nonneg (fun k => weight_nonneg N (j+l) θ hθ.le k)
  let C := 1+∑' k,w k
  refine ⟨C,by dsimp [C]; linarith,?_⟩
  intro z hz hzθ
  have hbound (k : ℕ) : ‖term N j l z k‖ ≤ z^(2*N+2)*w k :=
    term_bound N j l z θ hz hzθ k
  have hs := hw.mul_left (z^(2*N+2))
  have hsum : Summable (fun k => ‖term N j l z k‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hbound hs
  refine ⟨hsum,?_⟩
  calc
    |∑' k,term N j l z k| ≤ ∑' k,‖term N j l z k‖ := by
      rw [← Real.norm_eq_abs]
      exact norm_tsum_le_tsum_norm hsum
    _ ≤ ∑' k,z^(2*N+2)*w k := hsum.tsum_le_tsum hbound hs
    _ = z^(2*N+2)*(∑' k,w k) := tsum_mul_left
    _ ≤ C*z^(2*N+2) := by
      rw [mul_comm C]
      exact mul_le_mul_of_nonneg_left (by dsimp [C]; linarith) (pow_nonneg hz _)

#print axioms weight_summable
#print axioms term_bound
#print axioms shiftedEulerTail_bound
end HBL.V7.EulerTail
