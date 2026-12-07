import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Tactic

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace HBL.V7.Item16Reuse

theorem reciprocal_rational_layer (ρ : ℝ) :
    (∫ t in Ioi (1:ℝ), 2*t/(t^2+ρ^2)^2) = (1+ρ^2)⁻¹ := by
  let F := fun t : ℝ => -((t^2+ρ^2)⁻¹)
  have hD (t : ℝ) (ht : t ∈ Ici (1:ℝ)) :
      HasDerivAt F (2*t/(t^2+ρ^2)^2) t := by
    have ht0 : 0 < t := zero_lt_one.trans_le ht
    have hz : t^2+ρ^2 ≠ 0 := ne_of_gt (by positivity)
    have hd : HasDerivAt (fun x : ℝ => x^2+ρ^2) (2*t) t := by
      convert ((hasDerivAt_id t).pow 2).add_const (ρ^2) using 1 <;> norm_num [Pi.pow_apply, id_eq]
    convert (hd.inv hz).neg using 1
    simp [div_eq_mul_inv]
  have hTop : Tendsto (fun t : ℝ => t^2+ρ^2) atTop atTop := by
    apply tendsto_atTop.2
    intro L
    filter_upwards [eventually_ge_atTop (max 1 L)] with t ht
    have h1 : 1 ≤ t := (le_max_left (1:ℝ) L).trans ht
    have h2 : L ≤ t := (le_max_right (1:ℝ) L).trans ht
    have h3 := mul_nonneg (sub_nonneg.mpr h1) (show 0 ≤ t by linarith)
    nlinarith [sq_nonneg ρ]
  have hF : Tendsto F atTop (𝓝 0) := by
    simpa [F,Function.comp_def] using (tendsto_inv_atTop_zero.comp hTop).neg
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' hD (fun t ht => by positivity [show 0 < t from zero_lt_one.trans ht]) hF]
  simp [F]

theorem arctan_rational_tail (r : ℝ) (hr : 0 < r) :
    (∫ t in Ioi (1:ℝ), Real.pi*r/(t^2+r^2)) = Real.pi * Real.arctan r := by
  have hpoint (t : ℝ) : Real.pi*r/(t^2+r^2) =
      (Real.pi*r⁻¹) * (1+(t*r⁻¹)^2)⁻¹ := by
    have h₁ : t^2+r^2 ≠ 0 := ne_of_gt (by positivity)
    have h₂ : 1+(t*r⁻¹)^2 ≠ 0 := ne_of_gt (by positivity)
    field_simp
    ring
  simp_rw [hpoint]
  rw [integral_const_mul, integral_comp_mul_right_Ioi (fun x : ℝ => (1+x^2)⁻¹)
    1 (inv_pos.mpr hr), one_mul, integral_Ioi_inv_one_add_sq, Real.arctan_inv_of_pos hr]
  rw [inv_inv, smul_eq_mul]
  field_simp
  ring

#print axioms reciprocal_rational_layer
#print axioms arctan_rational_tail
end HBL.V7.Item16Reuse
