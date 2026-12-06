import HBL.HartreeKernelShortRange
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

/-!
Arbitrary-order undifferentiated multipole expansion of the actual
logarithmic kernel. This is the first part of v7 environment 5.
Uniform bounds on Euler derivatives are separate obligations.
-/
noncomputable section
open scoped BigOperators
namespace HBL.V7.Multipole
open HBL.Modulation.AffineTail

def coeff (n : ℕ) : ℝ := 1/(2*(n:ℝ)+1)

def partialSum (N : ℕ) (z : ℝ) : ℝ :=
  ∑ n ∈ Finset.range (N+1), coeff n*z^(2*n)

theorem log_series (z : ℝ) (hz : |z| < 1) :
    HasSum (fun n : ℕ => 2*coeff n*z^(2*n+1))
      (Real.log ((1+z)/(1-z))) := by
  have hp := abs_lt.mp hz
  rw [Real.log_div (by linarith : 1+z ≠ 0) (by linarith : 1-z ≠ 0)]
  exact Real.hasSum_log_sub_log_of_abs_lt_one hz

theorem normalized_series (z : ℝ) (hz : |z| < 1) (hne : z ≠ 0) :
    HasSum (fun n : ℕ => coeff n*z^(2*n))
      (Real.log ((1+z)/(1-z))/(2*z)) := by
  have h := (log_series z hz).mul_left (2*z)⁻¹
  have he (n : ℕ) :
      (2*z)⁻¹*(2*coeff n*z^(2*n+1)) = coeff n*z^(2*n) := by
    rw [pow_succ]
    field_simp [hne]
  simp_rw [he] at h
  simpa only [div_eq_mul_inv,mul_comm] using h

theorem normalized_remainder (N : ℕ) (z θ : ℝ)
    (hz : 0 < z) (hθ : z ≤ θ) (hθ1 : θ < 1) :
    |Real.log ((1+z)/(1-z))/(2*z)-partialSum N z| ≤
      (1-θ^2)⁻¹*z^(2*N+2) := by
  have hz1 : z < 1 := hθ.trans_lt hθ1
  have ht0 : 0 ≤ θ := hz.le.trans hθ
  have hd : 0 < 1-z^2 := by nlinarith
  have hdt : 0 < 1-θ^2 := by nlinarith
  have h := Real.sum_range_sub_log_div_le
    (by rwa [abs_of_pos hz]) (N+1)
  rw [abs_of_pos hz] at h
  have hsum :
      (∑ n ∈ Finset.range (N+1), z^(2*n+1)/(2*(n:ℝ)+1)) =
        z*partialSum N z := by
    rw [partialSum,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro n hn
    rw [coeff,pow_succ]
    ring
  have hraw : |1/2*Real.log ((1+z)/(1-z))-z*partialSum N z| ≤
      z^(2*(N+1)+1)/(1-z^2) := by
    rw [← hsum]
    exact h
  have he : 1/2*Real.log ((1+z)/(1-z))-z*partialSum N z =
      z*(Real.log ((1+z)/(1-z))/(2*z)-partialSum N z) := by
    field_simp [hz.ne']
  rw [he,abs_mul,abs_of_pos hz] at hraw
  have hpow : 2*(N+1)+1 = (2*N+2)+1 := by omega
  rw [hpow,pow_succ] at hraw
  have hfirst : |Real.log ((1+z)/(1-z))/(2*z)-partialSum N z| ≤
      (1-z^2)⁻¹*z^(2*N+2) := by
    have hmul : z * |Real.log ((1+z)/(1-z))/(2*z)-partialSum N z| ≤
        z*((1-z^2)⁻¹*z^(2*N+2)) := by
      calc
        _ ≤ z^(2*N+2)*z/(1-z^2) := hraw
        _ = _ := by ring
    by_contra! hbad
    exact (not_lt_of_ge hmul) (mul_lt_mul_of_pos_left hbad hz)
  have hinv : (1-z^2)⁻¹ ≤ (1-θ^2)⁻¹ := by
    apply (inv_le_inv₀ hd hdt).2
    have hs := pow_le_pow_left₀ hz.le hθ 2
    linarith
  exact hfirst.trans (mul_le_mul_of_nonneg_right hinv (pow_nonneg hz.le _))

def A (n : ℕ) (r : ℝ) : ℝ :=
  16*Real.pi*hartreeKappa*coeff n*(r⁻¹)^(2*n+1)*(kernelBracket r)⁻¹^3

def B (n : ℕ) (ρ : ℝ) : ℝ :=
  ρ^(2*n+1)*(kernelBracket ρ)⁻¹^3

theorem radial_log_ratio (r ρ : ℝ) (hr : 0 < r) (hρ : 0 < ρ) (hlt : ρ < r) :
    hartreeRadialLog r ρ = Real.log ((1+ρ/r)/(1-ρ/r)) := by
  unfold hartreeRadialLog
  rw [abs_of_pos (sub_pos.mpr hlt)]
  congr 1
  field_simp [hr.ne',sub_ne_zero.mpr hlt.ne']

theorem separated_kernel_series (r ρ : ℝ)
    (hr : 0 < r) (hρ : 0 < ρ) (hlt : ρ < r) :
    HasSum (fun n => A n r*B n ρ) (hartreeKernel r ρ) := by
  let z := ρ/r
  have hz : 0 < z := div_pos hρ hr
  have hz1 : z < 1 := (div_lt_one hr).2 hlt
  have h := (log_series z (by rwa [abs_of_pos hz])).mul_left
    (8*Real.pi*hartreeKappa*(kernelBracket r)⁻¹^3*(kernelBracket ρ)⁻¹^3)
  have he (n : ℕ) :
      (8*Real.pi*hartreeKappa*(kernelBracket r)⁻¹^3*(kernelBracket ρ)⁻¹^3)*
        (2*coeff n*z^(2*n+1)) = A n r*B n ρ := by
    unfold A B z
    rw [div_pow,div_eq_mul_inv,← inv_pow]
    ring
  simp_rw [he] at h
  change HasSum (fun n => A n r*B n ρ)
    (8*Real.pi*hartreeKappa*(kernelBracket r)⁻¹^3*(kernelBracket ρ)⁻¹^3*hartreeRadialLog r ρ)
  rw [radial_log_ratio r ρ hr hρ hlt]
  exact h

#print axioms log_series
#print axioms normalized_series
#print axioms normalized_remainder
#print axioms separated_kernel_series
end HBL.V7.Multipole
