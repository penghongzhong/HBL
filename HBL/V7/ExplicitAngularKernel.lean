import HBL.V7.SphericalCoordinateMeasure
import HBL.V7.AngularCoordinateIntegral
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic

/-!
Original v7 environment 2 with the actual sphere and axial vector.
The two inputs are the proved measure pushforward and the independently
proved one-dimensional logarithmic integral.
-/
noncomputable section
open Set MeasureTheory
namespace HBL.V7.Spherical
open HBL.V7.Angular HBL.Modulation.AffineTail

def axis : E3 := EuclideanSpace.single 0 1

theorem axis_norm : ‖axis‖ = 1 := by
  unfold axis
  simp

theorem axis_inner (x : E3) : inner ℝ axis x = x 0 := by
  unfold axis
  simp [EuclideanSpace.inner_single_left]

theorem angular_distance_sq (r ρ : ℝ) (ω : S2) :
    ‖r • axis - ρ • (ω : E3)‖ ^ 2 = denominator r ρ (coord ω) := by
  rw [norm_sub_sq_real,real_inner_smul_left,real_inner_smul_right,axis_inner]
  simp only [norm_smul,axis_norm,norm_sphere_point,Real.norm_eq_abs,mul_one,sq_abs]
  unfold denominator coord
  ring

theorem pointKernel_axis (r ρ : ℝ) (ω : S2) :
    pointKernel axis r ρ ω = (denominator r ρ (coord ω))⁻¹ := by
  unfold pointKernel
  rw [← inv_pow,angular_distance_sq]

theorem explicit_angular_kernel (r ρ : ℝ)
    (hr : 0 < r) (hρ : 0 < ρ) (hne : r ≠ ρ) :
    angularIntegral axis r ρ =
      (2*Real.pi/(r*ρ))*Real.log ((r+ρ)/|r-ρ|) := by
  have hm : Measurable (fun u : ℝ => (denominator r ρ u)⁻¹) := by
    unfold denominator
    fun_prop
  unfold angularIntegral
  simp_rw [pointKernel_axis]
  rw [angular_coordinate_pushforward _ hm,
    ← integral_Ioc_eq_integral_Icc,
    ← intervalIntegral.integral_of_le (by norm_num : (-1:ℝ) ≤ 1),
    explicit_logarithmic_row_from_coordinate_integral r ρ hr hρ hne]
  rfl

#print axioms axis_norm
#print axioms angular_distance_sq
#print axioms explicit_angular_kernel
end HBL.V7.Spherical
