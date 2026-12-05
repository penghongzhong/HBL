import HBL.V7.KernelAudit
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic

/-!
The exact one-dimensional evaluation needed for v7 environment 2.
The actual sphere-to-coordinate measure pushforward is a separate obligation.
-/
noncomputable section
open Set MeasureTheory
namespace HBL.V7.Angular
open HBL.Modulation.AffineTail

def denominator (r ρ u : ℝ) : ℝ := r^2+ρ^2-2*r*ρ*u

theorem denominator_pos (r ρ u : ℝ)
    (hr : 0 < r) (hρ : 0 < ρ) (hne : r ≠ ρ) (hu : u ≤ 1) :
    0 < denominator r ρ u := by
  have hs : 0 < (r-ρ)^2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hne)
  have hm : 0 ≤ 2*r*ρ*(1-u) := by positivity
  unfold denominator
  nlinarith

def primitive (r ρ u : ℝ) : ℝ :=
  -(2*r*ρ)⁻¹ * Real.log (denominator r ρ u)

theorem primitive_derivative (r ρ u : ℝ)
    (hr : 0 < r) (hρ : 0 < ρ) (hne : r ≠ ρ) (hu : u ≤ 1) :
    HasDerivAt (primitive r ρ) (denominator r ρ u)⁻¹ u := by
  have hd : HasDerivAt (denominator r ρ) (-2*r*ρ) u := by
    convert (hasDerivAt_const u (r^2+ρ^2)).sub
      ((hasDerivAt_id u).const_mul (2*r*ρ)) using 1
    · rfl
    · simp only [id_eq,mul_one]
      ring
  have hpos := denominator_pos r ρ u hr hρ hne hu
  have h := (hd.log hpos.ne').const_mul (-(2*r*ρ)⁻¹)
  change HasDerivAt (primitive r ρ)
    (-(2*r*ρ)⁻¹*((-2*r*ρ)/denominator r ρ u)) u at h
  convert h using 1
  field_simp [hr.ne',hρ.ne',hpos.ne']

theorem oneDimensional_angular_integral (r ρ : ℝ)
    (hr : 0 < r) (hρ : 0 < ρ) (hne : r ≠ ρ) :
    (∫ u in (-1 : ℝ)..1, (denominator r ρ u)⁻¹) =
      (1/(r*ρ))*hartreeRadialLog r ρ := by
  have hC : Continuous (denominator r ρ) := by
    unfold denominator
    fun_prop
  have hcont : ContinuousOn (fun u => (denominator r ρ u)⁻¹) (Icc (-1) 1) :=
    hC.continuousOn.inv₀ (fun u hu => (denominator_pos r ρ u hr hρ hne hu.2).ne')
  have hint : IntervalIntegrable (fun u => (denominator r ρ u)⁻¹) volume (-1) 1 := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le (by norm_num : (-1:ℝ) ≤ 1)]
    exact hcont
  have hfcont : ContinuousOn (primitive r ρ) (Icc (-1) 1) := by
    intro u hu
    exact (primitive_derivative r ρ u hr hρ hne hu.2).continuousAt.continuousWithinAt
  have hf := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
    (by norm_num : (-1:ℝ) ≤ 1) hfcont
    (fun u hu => primitive_derivative r ρ u hr hρ hne hu.2.le) hint
  rw [hf]
  have h1 : denominator r ρ 1 = (r-ρ)^2 := by unfold denominator; ring
  have hn : denominator r ρ (-1) = (r+ρ)^2 := by unfold denominator; ring
  unfold primitive hartreeRadialLog
  rw [h1,hn,Real.log_pow,Real.log_pow,
    Real.log_div (by positivity : r+ρ ≠ 0) (abs_ne_zero.mpr (sub_ne_zero.mpr hne)),
    Real.log_abs]
  push_cast
  field_simp [hr.ne',hρ.ne']
  ring

theorem explicit_logarithmic_row_from_coordinate_integral (r ρ : ℝ)
    (hr : 0 < r) (hρ : 0 < ρ) (hne : r ≠ ρ) :
    (2*Real.pi)*(∫ u in (-1 : ℝ)..1, (denominator r ρ u)⁻¹) =
      HBL.V7.angularRow r ρ := by
  rw [oneDimensional_angular_integral r ρ hr hρ hne,HBL.V7.angularRow]
  ring

#print axioms denominator_pos
#print axioms primitive_derivative
#print axioms oneDimensional_angular_integral
#print axioms explicit_logarithmic_row_from_coordinate_integral
end HBL.V7.Angular
