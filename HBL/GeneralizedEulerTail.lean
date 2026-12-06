import HBL.GeneralizedMultipoleBounds
import HBL.V7.MultipoleEulerMajorant
import Mathlib.Analysis.Normed.Group.FunctionSeries

noncomputable section
open Set Filter Topology
namespace HBL.GeneralizedEulerTail
open HBL.GeneralizedCutoffClassification HBL.GeneralizedMultipoleBounds

def mode (alpha : ℝ) (j l n : ℕ) (z : ℝ) : ℝ :=
  coeff alpha n * (alpha-3-2*(n:ℝ))^j * (2*(n:ℝ))^l * z^(2*n)

theorem mode_polynomial_bound (alpha : ℝ) (j l n : ℕ) (z : ℝ)
    (ha : 0 < alpha) (hb : alpha < 3) :
    |mode alpha j l n z| ≤ (2*(n:ℝ)+3)^(j+l)*|z|^(2*n) := by
  have hn : 0 ≤ (n:ℝ) := Nat.cast_nonneg n
  have hp : |alpha-3-2*(n:ℝ)| ≤ 2*(n:ℝ)+3 := abs_le.mpr ⟨by linarith,by linarith⟩
  have hq : |2*(n:ℝ)| ≤ 2*(n:ℝ)+3 := by
    rw [abs_of_nonneg (by positivity)]
    linarith
  have hj := pow_le_pow_left₀ (abs_nonneg _) hp j
  have hl := pow_le_pow_left₀ (abs_nonneg _) hq l
  rw [abs_mul] at hl
  unfold mode
  simp only [abs_mul,abs_pow]
  calc
    _ ≤ 1 * (2*(n:ℝ)+3)^j * (2*(n:ℝ)+3)^l * |z|^(2*n) := by
      apply mul_le_mul_of_nonneg_right _ (pow_nonneg (abs_nonneg _) _)
      apply mul_le_mul _ hl (pow_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) _) (by positivity)
      exact mul_le_mul (coeff_abs_le_one alpha n ha hb) hj
        (pow_nonneg (abs_nonneg _) _) (by norm_num)
    _ = _ := by rw [one_mul,← pow_add]

theorem shifted_mode_bound (alpha : ℝ) (N j l k : ℕ) (z θ : ℝ)
    (ha : 0 < alpha) (hb : alpha < 3) (hz : |z| ≤ θ) :
    |mode alpha j l (N+1+k) z| ≤
      |z|^(2*N+2) * HBL.V7.EulerTail.weight (N+1) (j+l) θ k := by
  have hp : 2*((N+1+k:ℕ):ℝ)+3 ≤ 2*((k+(N+1)+2:ℕ):ℝ) := by
    push_cast
    linarith
  have hpow := pow_le_pow_left₀ (by positivity : 0 ≤ 2*((N+1+k:ℕ):ℝ)+3) hp (j+l)
  have hzpow : |z|^(2*(N+1+k)) ≤ |z|^(2*N+2)*θ^(2*k) := by
    rw [show 2*(N+1+k) = (2*N+2)+2*k by omega,pow_add]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg z) hz _)
      (pow_nonneg (abs_nonneg z) _)
  calc
    _ ≤ (2*((N+1+k:ℕ):ℝ)+3)^(j+l)*|z|^(2*(N+1+k)) :=
      mode_polynomial_bound alpha j l _ z ha hb
    _ ≤ (2*((k+(N+1)+2:ℕ):ℝ))^(j+l)*(|z|^(2*N+2)*θ^(2*k)) :=
      mul_le_mul hpow hzpow (by positivity) (by positivity)
    _ = _ := by unfold HBL.V7.EulerTail.weight; ring

theorem shifted_mode_summable_bound (alpha : ℝ) (N j l : ℕ) (θ : ℝ)
    (ha : 0 < alpha) (hb : alpha < 3) (hθ : 0 < θ) (hθ1 : θ < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ z : ℝ, |z| ≤ θ →
      Summable (fun k : ℕ => |mode alpha j l (N+1+k) z|) ∧
      |∑' k : ℕ,mode alpha j l (N+1+k) z| ≤ C*|z|^(2*N+2) := by
  let w := HBL.V7.EulerTail.weight (N+1) (j+l) θ
  have hw := HBL.V7.EulerTail.weight_summable (N+1) (j+l) θ hθ hθ1
  have hwn : 0 ≤ ∑' k,w k := tsum_nonneg
    (fun k => HBL.V7.EulerTail.weight_nonneg (N+1) (j+l) θ hθ.le k)
  let C := 1+∑' k,w k
  refine ⟨C,by dsimp [C]; linarith,?_⟩
  intro z hz
  have hbound (k : ℕ) : |mode alpha j l (N+1+k) z| ≤ |z|^(2*N+2)*w k :=
    shifted_mode_bound alpha N j l k z θ ha hb hz
  have hs := hw.mul_left (|z|^(2*N+2))
  have hsum : Summable (fun k : ℕ => |mode alpha j l (N+1+k) z|) :=
    Summable.of_nonneg_of_le (fun _ => abs_nonneg _) hbound hs
  refine ⟨hsum,?_⟩
  calc
    |∑' k : ℕ,mode alpha j l (N+1+k) z| ≤ ∑' k : ℕ,|mode alpha j l (N+1+k) z| := by
      simpa only [Real.norm_eq_abs] using
        (norm_tsum_le_tsum_norm (by simpa only [Real.norm_eq_abs] using hsum :
          Summable (fun k : ℕ => ‖mode alpha j l (N+1+k) z‖)))
    _ ≤ ∑' k,|z|^(2*N+2)*w k := hsum.tsum_le_tsum hbound hs
    _ = |z|^(2*N+2)*(∑' k,w k) := tsum_mul_left
    _ ≤ C*|z|^(2*N+2) := by
      rw [mul_comm C]
      exact mul_le_mul_of_nonneg_left (by dsimp [C]; linarith) (pow_nonneg (abs_nonneg _) _)

#print axioms mode_polynomial_bound
#print axioms shifted_mode_bound
#print axioms shifted_mode_summable_bound
end HBL.GeneralizedEulerTail
