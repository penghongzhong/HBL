import HBL.V7.Original37Scale

noncomputable section
open Set Filter Metric
open scoped Topology
namespace HBL.V7.Item37
open Original34TerminalCutoff

def cost (z : ℂ) (l k : ℕ) (s δ : ℝ) (n : ℕ) :=
  ‖unitCoef z l k (scale δ n)‖ * scale δ n ^ (3/2-s)

private theorem log_aux (L : ℕ) {δ : ℝ} (hd : 0 < δ) (n j : ℕ) (hj : j ≤ L) :
    |Real.log (scale δ n)| ^ j ≤
      (1 + |Real.log (1/2)|)^L * logWeight δ ^ L * (1 + (n:ℝ)^L) := by
  let B := 1 + |Real.log (1/2)|
  have hB : 1 ≤ B := by unfold B; exact le_add_of_nonneg_right (abs_nonneg _)
  have h1 : 1 ≤ logWeight δ := Real.one_le_sqrt.mpr (le_add_of_nonneg_right (sq_nonneg _))
  have h2 : |Real.log δ| ≤ logWeight δ := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (le_add_of_nonneg_left (by norm_num))
  let M := max 1 (n:ℝ)
  have hm : 1 ≤ M := le_max_left _ _
  have hn : (n:ℝ) ≤ M := le_max_right _ _
  have h : |Real.log (scale δ n)| ≤ B * logWeight δ * M := by
    rw [scale, Real.log_mul hd.ne' (by positivity),Real.log_pow]
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_of_nonneg (show 0 ≤ (n:ℝ) from Nat.cast_nonneg n)]
    change _ ≤ (1 + |Real.log (1/2)|) * logWeight δ * M
    rw [add_mul,add_mul,one_mul]
    apply add_le_add
    · exact h2.trans (le_mul_of_one_le_right (by linarith) hm)
    rw [mul_comm (n:ℝ)]
    exact mul_le_mul (le_mul_of_one_le_right (abs_nonneg _) h1) hn (by positivity)
      (mul_nonneg (abs_nonneg _) (by linarith))
  apply (pow_le_pow_left₀ (abs_nonneg _) h j).trans
  have hp : 1 ≤ B * logWeight δ * M := one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le hB h1) hm
  apply (pow_le_pow_right₀ hp hj).trans
  rw [mul_pow,mul_pow]
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (pow_nonneg (by linarith : 0 ≤ B) L)
    (pow_nonneg (by linarith : 0 ≤ logWeight δ) L))
  unfold M
  rcases le_total 1 (n:ℝ) with he|he
  · rw [max_eq_right he]; exact le_add_of_nonneg_left zero_le_one
  rw [max_eq_left he,one_pow]; exact le_add_of_nonneg_right (by positivity)

theorem shell_cost {ν s : ℝ} (hs : s < ν + 1)
    (z : ℂ) (hz : ν - 1/2 ≤ z.re) (l k L : ℕ) (hl : l ≤ L) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ δ : ℝ, 0 < δ → δ < 1 →
      Summable (cost z l k s δ) ∧
      (∑' n, cost z l k s δ n) ≤ C * (δ^(ν+1-s)*logWeight δ^L) := by
  let r := (1/2:ℝ) ^ (ν+1-s)
  have hr : 0 < r := Real.rpow_pos_of_pos (by norm_num) _
  have hr' : r < 1 :=
    Real.rpow_lt_one (by norm_num) (by norm_num) (by linarith)
  let u := fun n : ℕ => r^n + (n:ℝ)^L * r^n
  have hu : Summable u := (summable_geometric_of_lt_one hr.le hr').add
    (summable_pow_mul_geometric_of_norm_lt_one L (by rw [Real.norm_eq_abs,abs_of_pos hr]; exact hr'))
  let B := (l.choose k : ℝ) * (1 + |Real.log (1/2)|)^L
  have hb : 0 ≤ B := by unfold B; positivity
  have ht : 0 ≤ ∑' n, u n := tsum_nonneg fun n => by unfold u; positivity
  refine ⟨B * ∑' n, u n, mul_nonneg hb ht,?_⟩
  intro δ hd hd'
  let D := δ^(ν+1-s)*logWeight δ^L
  have hs' := hu.mul_left (B * D)
  have h0 (n : ℕ) : 0 ≤ cost z l k s δ n := by unfold cost scale; positivity
  have he (n : ℕ) : cost z l k s δ n ≤ B*D * u n := by
    have hp : 0 < scale δ n := by unfold scale; positivity
    have hp' : scale δ n ≤ 1 := (mul_le_of_le_one_right hd.le
      (show (1/2:ℝ)^n ≤ 1 from pow_le_one₀ (by norm_num) (by norm_num))).trans hd'.le
    have he1 : (scale δ n)^(z.re+ (3/2-s)) ≤ δ^(ν+1-s) * r^n := by
      apply (Real.rpow_le_rpow_of_exponent_ge hp hp' (show ν+1-s ≤ z.re+(3/2-s) by linarith)).trans
      unfold scale r
      rw [Real.mul_rpow hd.le (by positivity),← Real.rpow_natCast_mul (by norm_num),
        mul_comm (n:ℝ), Real.rpow_mul_natCast (by norm_num)]
    unfold cost unitCoef
    simp only [norm_mul,norm_pow,Complex.norm_cpow_eq_rpow_re_of_pos hp,
      Complex.norm_real,Real.norm_eq_abs,Complex.norm_natCast]
    calc
      _ = (l.choose k:ℝ) * scale δ n ^ (z.re + (3/2-s)) * |Real.log (scale δ n)|^(l-k) := by
        rw [Real.rpow_add hp]; ring
      _ ≤ (l.choose k:ℝ) * (δ^(ν+1-s)*r^n) *
          ((1+|Real.log (1/2)|)^L * logWeight δ ^ L * (1+(n:ℝ)^L)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left he1 (Nat.cast_nonneg _))
          (log_aux L hd n (l-k) ((Nat.sub_le _ _).trans hl)) (by positivity) (by positivity)
      _ = B * D * u n := by unfold B D u; ring
  have hsm := Summable.of_nonneg_of_le h0 he hs'
  refine ⟨hsm, (hsm.tsum_le_tsum he hs').trans ?_⟩
  rw [tsum_mul_left]
  unfold D
  exact le_of_eq (by ring)

#print axioms shell_cost
end HBL.V7.Item37
