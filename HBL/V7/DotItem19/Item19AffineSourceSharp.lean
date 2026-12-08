import HBL.V7.DotItem16.Item16ActualTailLimit
import HBL.V7.DotItem17.Item17BubbleScale
import HBL.AffineTailCutoff
import Mathlib.Analysis.SpecialFunctions.Log.Basic

noncomputable section
open Set MeasureTheory Filter
open scoped Topology
namespace HBL.V7.Item19
open HBL.Modulation.AffineTail HBL.V7.Item16Reuse HBL.V7.Item17Reuse

/-- The exact generic cutoff used in the frozen affine tail, with no sign restriction on the cutoff. -/
theorem affine_nonlocal_tail_zero (χ : ℝ → ℝ) (hχ : Continuous χ)
    (hfar : ∀ r ≥ 2, χ r = 1) :
    Tendsto (fun r : ℝ => r^3 * nonlocalApply (fun x => χ x * x) r) atTop (𝓝 0) := by
  obtain ⟨B,hB,hBd⟩ := ((isCompact_Icc (a:= (0:ℝ)) (b:=2)).image hχ).isBounded.exists_pos_norm_le
  let M := max 1 B
  have hM : 0 ≤ M := zero_le_one.trans (le_max_left _ _)
  have hBound (x : ℝ) (hx : 0 < x) : |χ x * x| ≤ M*x*Real.sqrt (1+x^2) := by
    have h : |χ x| ≤ M := by
      by_cases h2 : 2 ≤ x
      · rw [hfar x h2,abs_one]
        exact le_max_left _ _
      · exact (hBd (χ x) ⟨x,⟨hx.le,le_of_not_ge h2⟩,rfl⟩).trans (le_max_right _ _)
    have hs : 1 ≤ Real.sqrt (1+x^2) := by
      exact Real.sqrt_one.symm.le.trans (Real.sqrt_le_sqrt (by nlinarith [sq_nonneg x]))
    rw [abs_mul,abs_of_pos hx]
    calc
      |χ x| * x ≤ M*x := mul_le_mul_of_nonneg_right h hx.le
      _ = M*x*1 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hs (mul_nonneg hM hx.le)
  have hq : Tendsto (fun r => (χ r * r) / r^2) atTop (𝓝 0) := by
    apply (tendsto_inv_atTop_zero : Tendsto (fun r : ℝ => r⁻¹) atTop (𝓝 0)).congr'
    filter_upwards [eventually_gt_atTop (2:ℝ)] with r hr
    rw [hfar r hr.le,one_mul]
    field_simp [show r ≠ 0 by linarith]
  simpa using original16_actual_operator_limit (fun x => χ x * x)
    ((hχ.mul continuous_id).measurable.aemeasurable) M 0 hM hBound hq

theorem affine_exact_channel_tail_limits (χ : ℝ → ℝ) (hχ : Continuous χ)
    (hfar : ∀ r ≥ 2, χ r = 1) :
    Tendsto (fun r : ℝ => r^3 * hMinusApply (fun x => χ x*x) r) atTop (𝓝 (-3)) ∧
    Tendsto (fun r : ℝ => r^3 * hPlusApply (fun x => χ x*x) r) atTop (𝓝 (-9)) := by
  let q : ℝ → ℝ := fun x => χ x*x
  have he (r : ℝ) (hr : 2 < r) : deriv (deriv q) r = 0 ∧ q r = r := by
    have hq (s : ℝ) (hs : 2 < s) : q =ᶠ[𝓝 s] fun y : ℝ => y := by
      filter_upwards [Ioi_mem_nhds hs] with y hy
      change χ y * y = y
      rw [hfar y (le_of_lt hy), one_mul]
    have hD : deriv q =ᶠ[𝓝 r] fun _ : ℝ => 1 := by
      filter_upwards [Ioi_mem_nhds hr] with s hs
      rw [(hq s hs).deriv_eq, deriv_id'']
    refine ⟨?_,?_⟩
    · rw [hD.deriv_eq, deriv_const]
    · exact (hq r hr).eq_of_nhds
  constructor
  · apply potential_four_limit.neg.congr'
    filter_upwards [eventually_gt_atTop (2:ℝ)] with r hr
    change -(r^4*potential r) = r^3 * hMinusApply q r
    rw [hMinusApply,(he r hr).1,(he r hr).2]
    ring
  · have ht := (potential_four_limit.const_mul (-3)).sub (affine_nonlocal_tail_zero χ hχ hfar)
    apply (show Tendsto (fun r => -3 * (r^4*potential r) - r^3*nonlocalApply q r) atTop (𝓝 (-9)) by
      convert ht using 1; norm_num).congr'
    filter_upwards [eventually_gt_atTop (2:ℝ)] with r hr
    change _ = r^3 * hPlusApply q r
    rw [hPlusApply,(he r hr).1,(he r hr).2]
    ring

#print axioms affine_nonlocal_tail_zero
#print axioms affine_exact_channel_tail_limits
end HBL.V7.Item19
