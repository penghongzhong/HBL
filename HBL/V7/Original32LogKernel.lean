module
public import HBL.V7.Original32Core
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
The kernel here is precisely the logarithmic row in the angular integral formula.
Its value at zero is 4π/ρ². On the physically used set ρ > |r| the same expression
gives the even continuation in the signed variable r.
-/
@[expose] public section
noncomputable section
open MeasureTheory Set
namespace HBL.V7.Original32

def logKernel (r ρ : ℝ) : ℝ :=
  if r = 0 then 4*Real.pi*(ρ⁻¹)^2
  else (2*Real.pi/(ρ*r))*Real.log ((ρ+r)/|ρ-r|)

theorem logKernel_standard (r ρ : ℝ) (hr : 0 < r) :
    logKernel r ρ = (2*Real.pi/(r*ρ))*Real.log ((r+ρ)/|r-ρ|) := by
  rw [logKernel, ite_eq_right hr.ne', mul_comm ρ r, add_comm ρ r, abs_sub_comm ρ r]

theorem logKernel_zero (ρ : ℝ) : logKernel 0 ρ = 4*Real.pi*(ρ⁻¹)^2 := by
  rw [logKernel, ite_eq_left (rfl : (0:ℝ) = 0)]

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

theorem logKernel_series (r ρ : ℝ) (hlt : |r| < ρ) :
    HasSum (fun n : ℕ => (4*Real.pi)*(ρ⁻¹)^2 * (coeff n*(r/ρ)^(2*n))) (logKernel r ρ) := by
  have hp : 0 < ρ := (abs_nonneg _).trans_lt hlt
  unfold logKernel
  by_cases hz : r = 0
  · rw [ite_eq_left hz]
    subst r
    convert (hasSum_single (f := fun n : ℕ =>
      (4*Real.pi)*(ρ⁻¹)^2*(coeff n*(0/ρ)^(2*n))) 0 (fun n hn => by
        have hpow : 2*n ≠ 0 := by omega
        simp [zero_pow hpow])) using 1
    norm_num [coeff]
  · rw [ite_eq_right hz]
    have hratio : |r/ρ| < 1 := by
      rw [abs_div,abs_of_pos hp]
      exact (div_lt_one hp).2 hlt
    have hd := (le_abs_self r).trans_lt hlt
    have he : (ρ+r)/|ρ-r| = (1+r/ρ)/(1-r/ρ) := by
      rw [abs_of_pos (sub_pos.mpr hd)]
      field_simp [hp.ne',sub_ne_zero.mpr hd.ne']
    have h := (normalized_series (r/ρ) hratio (div_ne_zero hz hp.ne')).mul_left
      (4*Real.pi*(ρ⁻¹)^2)
    rw [he]
    convert h using 1
    field_simp [hp.ne',hz]
    ring

def logModes : Modes := ⟨logKernel, logKernel_series⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- Both estimates for all orders 0,1,2 with no singular derivative convention at 0.
The normed-space statement includes E = ℝ and E = ℂ. -/
theorem log_remote_to_inner (J : ℕ) {a b : ℝ} (ha : 0 < a) (hab : a < b/2) (f : ℝ → E)
    (hf : IntegrableOn f (Ioi b)) (hsupp : ∀ ρ ∈ Ioo 0 b, f ρ = 0) :
    (∀ j, 0 < errorConstant J j) ∧
    (∀ n : ℕ, IntegrableOn (fun ρ : ℝ => ((ρ⁻¹)^(2*n)) • f ρ) (Ioi b)) ∧
    IntegrableOn (fun ρ : ℝ => (ρ⁻¹)^(2*J+2) * ‖f ρ‖) (Ioi b) ∧
    (∫ ρ in Ioi (0:ℝ), (logKernel 0 ρ * ρ^2) • f ρ) = (4*Real.pi) • (∫ ρ in Ioi b, f ρ) ∧
    ∀ r ∈ Icc 0 a,
      IntegrableOn (fun ρ => (logKernel r ρ * ρ^2) • f ρ) (Ioi (0:ℝ)) ∧
      (∫ ρ in Ioi (0:ℝ), (logKernel r ρ * ρ^2) • f ρ) = (4*Real.pi) •
        (∑ n ∈ Finset.range (J+1), (coeff n * r^(2*n)) • moment b f n) + remainder logModes J b f r ∧
      remainder logModes J b f r = jet J 0 b f r ∧
      (∀ j : ℕ, j < 2 → HasDerivAt (iteratedDeriv j (remainder logModes J b f))
        (iteratedDeriv (j+1) (remainder logModes J b f) r) r) ∧
      ∀ j : ℕ, j ≤ 2 →
        ‖iteratedDeriv j (remainder logModes J b f) r‖ ≤
          errorConstant J j * r^(2*J+2-j) * (∫ ρ in Ioi b, (ρ⁻¹)^(2*J+2) * ‖f ρ‖) ∧
        ∀ M : ℝ, 0 ≤ M → BddAbove (weightedValues M f) →
          ‖iteratedDeriv j (remainder logModes J b f) r‖ ≤
            errorConstant J j * b^((1:ℤ)-(j:ℤ)) * (a/b)^(2*J+2-j) * weightedSup M f := by
  exact remote_to_inner_core logModes J ha hab f hf hsupp

#print axioms logKernel_standard
#print axioms logKernel_zero
#print axioms logKernel_series
#print axioms log_remote_to_inner
end HBL.V7.Original32
