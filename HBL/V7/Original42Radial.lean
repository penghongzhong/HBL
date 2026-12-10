module
public import HBL.V7.Original42Diagonal

/-! Finite expansion of the actual logarithmic row in u=ρ². The
moments use the full interval. No endpoint weight quantization is assumed. -/
@[expose] public section
noncomputable section
open Complex MeasureTheory Set
namespace HBL.V7.Item42
variable {d : Direction} {H x r w : ℝ} {J M : ℕ} {a : Row} {b g : ℕ → Row}

def kernel (r u : ℝ) := 2 * Real.log (r + Real.sqrt u) - Real.log (u-r^2)
def row (r : ℝ) (a : Row) : Row := fun u => kernel r u * a u
def momentRow (a : Row) (m : ℕ) : Row := fun u => (Real.sqrt u : ℂ)^(2*m+1)*a u
def factor (r : ℝ) (m : ℕ) : ℂ :=
  (2 * Original32.coeff m : ℝ) / (r:ℂ)^(2*m+1)
def remainderRow (r : ℝ) (M : ℕ) (a b : Row) : Row :=
  fun u => row r a u - (∑ m ∈ Finset.range (M+1), factor r m * momentRow a m u)
    - logRow (r^2) b u

theorem kernel_log {ρ : ℝ} (hr : 0 < r) (hρ : 0 ≤ ρ) (hn : ρ ≠ r) :
    kernel r (ρ^2) = Real.log ((r+ρ)/|r-ρ|) := by
  have ha : r + ρ ≠ 0 := by positivity
  have hs := sub_ne_zero.mpr hn
  rw [kernel,Real.sqrt_sq hρ,show ρ^2-r^2 = (ρ-r)*(r+ρ) by ring,
    Real.log_mul hs ha, abs_sub_comm r ρ, Real.log_div ha (abs_ne_zero.mpr hs), Real.log_abs]
  ring

theorem kernel_row {ρ : ℝ} (hr : 0 < r) (hρ : 0 < ρ) (hn : ρ ≠ r) :
    (Real.pi/r) * (2*ρ) * kernel r (ρ^2) = Original32.logKernel r ρ * ρ^2 := by
  rw [kernel_log hr hρ.le hn,Original32.logKernel_standard _ _ hr]
  field_simp

theorem center (d : Direction) (H x w : ℝ) (f : Row) :
    coef d H 0 f w = wave d 0 w x * coef d H x f w := by
  unfold coef
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro u _
  simp only [wave,ofReal_zero,sub_zero]
  rw [← mul_assoc,← Complex.exp_add]
  congr 2
  ring

structure Data (d : Direction) (H r : ℝ) (J M : ℕ) (a : Row) (b g : ℕ → Row) : Prop where
  pos : 0 < r
  diag : Diagonal d H (r^2) J b
  value : b 0 (r^2) = a (r^2)
  regular : Jet H (J+1) g
  rem : g 0 = remainderRow r M a (b 0)
  momInt : ∀ m ≤ M, IntervalIntegrable (momentRow a m) volume 0 H

def moments (d : Direction) (H r w : ℝ) (M : ℕ) (a : Row) :=
  ∑ m ∈ Finset.range (M+1), factor r m * coef d H 0 (momentRow a m) w

theorem Data.split (h : Data d H r J M a b g) (w : ℝ) :
    coef d H 0 (row r a) w = moments d H r w M a +
      wave d 0 w (r^2) * (coef d H (r^2) (logRow (r^2) (b 0)) w +
        coef d H (r^2) (g 0) w) := by
  rw [mul_add,← center,← center]
  let f := fun m u => factor r m * (wave d 0 w u * momentRow a m u)
  have hi (m) (hm : m ∈ Finset.range (M+1)) : IntervalIntegrable (f m) volume 0 H :=
    (wInt d (h.momInt m (Nat.le_of_lt_succ (Finset.mem_range.mp hm))) 0 w).const_mul _
  have hm : moments d H r w M a = ∫ u in (0:ℝ)..H, ∑ m ∈ Finset.range (M+1), f m u := by
    rw [intervalIntegral.integral_finsetSum hi]
    simp only [moments,coef,f,intervalIntegral.integral_const_mul]
  have hsum : IntervalIntegrable (fun u => ∑ m ∈ Finset.range (M+1), f m u) volume 0 H :=
    by
      have h' : (fun u => ∑ m ∈ Finset.range (M+1), f m u) =
          ∑ m ∈ Finset.range (M+1), f m := by funext u; rw [Finset.sum_apply]
      rw [h']
      exact IntervalIntegrable.sum _ hi
  rw [hm]
  unfold coef
  rw [← intervalIntegral.integral_add (wInt d (h.diag.logInt 0 (by omega)) 0 w)
    (wInt d (h.regular.int 0 (by omega)) 0 w),
    ← intervalIntegral.integral_add hsum ((wInt d (h.diag.logInt 0 (by omega)) 0 w).add
      (wInt d (h.regular.int 0 (by omega)) 0 w))]
  apply intervalIntegral.integral_congr
  intro u _
  dsimp only
  rw [h.rem]
  unfold remainderRow
  simp only [f,mul_sub,Finset.mul_sum,mul_left_comm (wave d 0 w u) (factor r _)]
  ring

#print axioms kernel_row
#print axioms center
#print axioms Data.split
end HBL.V7.Item42
