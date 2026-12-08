import HBL.V7.DotItem19.Item19QuadraticLogResidual

noncomputable section
open Set MeasureTheory Filter
open scoped Topology ContDiff
namespace HBL.V7.Item19
open HBL.Modulation.AffineTail HBL.V7.Item17Reuse

def quadraticLogResidual (χ : ℝ → ℝ) (om : ℝ) (r : ℝ) : ℝ :=
  om*resonanceMinus r - hPlusApply (quadraticLogProfile χ om) r

theorem quadraticLogProfile_second_deriv_far
    (χ : ℝ → ℝ) (hfar : ∀ r ≥ 2, χ r = 1) (om r : ℝ) (hr : 2 < r) :
    deriv (deriv (quadraticLogProfile χ om)) r = -om + 5*om/(r^2) := by
  let b := quadraticLogProfile χ om
  have first (t : ℝ) (ht : 2 < t) : deriv b t = -om*t-5*om*t⁻¹ := by
    have hbare : HasDerivAt (quadraticLogBare om) (-om*t-5*om*t⁻¹) t := by
      have h := (((hasDerivAt_id t).pow 2).const_mul (-om/2)).sub
        ((Real.hasDerivAt_log (show t ≠ 0 by linarith)).const_mul (5*om))
      unfold quadraticLogBare
      convert h using 1
      · funext y
        simp only [Pi.sub_apply,Pi.pow_apply,id_eq]
      · simp only [id_eq,mul_one]
        ring
    have he : b =ᶠ[𝓝 t] quadraticLogBare om := by
      filter_upwards [Ioi_mem_nhds ht] with x hx
      change 2 < x at hx
      simp [b,quadraticLogProfile,hfar x hx.le]
    rw [he.deriv_eq,hbare.deriv]
  have he : deriv b =ᶠ[𝓝 r] fun x => -om*x-5*om*x⁻¹ := by
    filter_upwards [Ioi_mem_nhds hr] with x hx
    exact first x hx
  have hn : r ≠ 0 := by linarith
  have Hd := ((hasDerivAt_id r).const_mul (-om)).sub (((hasDerivAt_id r).inv hn).const_mul (5*om))
  change deriv (deriv b) r = _
  rw [he.deriv_eq,show deriv (fun x : ℝ => -om*x-5*om*x⁻¹) r = _ from Hd.deriv]
  simp only [id_eq,mul_one]
  ring

/-- Exact original §2.19 real-channel residual: the local r^{-2} term cancels
and the remaining cubic tail has the actual full nonlocal coefficient. -/
theorem quadraticLogResidual_exact_cubic_limit (χ : ℝ → ℝ) (hχ : ContDiff ℝ 2 χ)
    (hzero : ∀ r ≤ 1, χ r = 0) (hfar : ∀ r ≥ 2, χ r = 1) (om : ℝ) :
    Tendsto (fun r => r^3*quadraticLogResidual χ om r) atTop
      (𝓝 (-2*hartreeKappa*om*Real.pi^3)) := by
  let b := quadraticLogProfile χ om
  have ht1 := phase_defect_cubic_remainder.const_mul (-om)
  have ht2 := potential_fifth_remainder.const_mul (-3*om/2)
  have ht3 := (potential_four_limit.mul log_over_radius_zero).const_mul (-15*om)
  have ht4 := quadraticLogProfile_nonlocal_tail χ hχ hzero hfar om
  have ht : Tendsto (fun r => (-om)*(r^3*(1-wB r)-r/2) +
      (-3*om/2)*(r*(r^4*potential r-3)) +
      (-15*om)*((r^4*potential r)*(Real.log r/r)) +
      r^3*nonlocalApply b r) atTop (𝓝 (-2*hartreeKappa*om*Real.pi^3)) := by
    simpa only [mul_zero,add_zero,zero_add] using ((ht1.add ht2).add ht3).add ht4
  apply ht.congr'
  filter_upwards [eventually_gt_atTop (2:ℝ)] with r hr
  have hn : r ≠ 0 := by linarith
  have he : b r = -om/2*r^2-5*om*Real.log r := by
    simp [b,quadraticLogProfile,quadraticLogBare,hfar r hr.le]
  unfold quadraticLogResidual hPlusApply
  rw [quadraticLogProfile_second_deriv_far χ hfar om r hr]
  change _ = r^3*(om*wB r-(-(-om+5*om/r^2)-3*potential r*b r-nonlocalApply b r))
  rw [he]
  field_simp [hn]
  ring

#print axioms quadraticLogResidual_exact_cubic_limit
end HBL.V7.Item19
