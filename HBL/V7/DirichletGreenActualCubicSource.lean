import HBL.V7.DirichletGreenActualSlope
import HBL.AffineTailMinusAsymptotics
import HBL.AngularHartreeComposition

noncomputable section
open MeasureTheory Set Filter
open scoped Topology
namespace HBL.V7.DirichletGreenActualCubicSource
open HBL.Modulation HBL.Modulation.AffineTail HBL.Modulation.Monopole
open HBL.V7.DirichletGreenActualSlope HBL.V7.DirichletGreenCubicLimit

-- Reuse of Dot item 17 elementary asymptotic identities on the public base.
private theorem defect_exact (r : ℝ) (hr : 0 < r) :
    r^2*(1-resonanceMinus r) = resonanceMinus r^2/(1+resonanceMinus r) := by
  have hB : 0 ≤ resonanceMinus r := by unfold resonanceMinus radialResonanceMinus bubble; positivity
  have hs : resonanceMinus r ^ 2 = r^2/(1+r^2) := by
    rw [resonanceMinus_def, mul_pow, bubble_sq]
    rfl
  have he := (div_eq_iff (show 1+r^2 ≠ 0 by positivity)).1 hs.symm
  apply (eq_div_iff (show 1+resonanceMinus r ≠ 0 by positivity)).2
  calc
    _ = r^2-r^2*resonanceMinus r^2 := by ring
    _ = _ := by linarith

private theorem defect_scaled :
    Tendsto (fun r : ℝ => r^2*(1-resonanceMinus r)) atTop (𝓝 (1/2)) := by
  have h := (resonanceMinus_tendsto_one.pow 2).div
    (resonanceMinus_tendsto_one.const_add 1) (by norm_num)
  apply (show Tendsto (fun r => resonanceMinus r^2/(1+resonanceMinus r)) atTop
      (𝓝 (1/2)) by convert h using 1; norm_num).congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with r hr
  exact (defect_exact r hr).symm

private theorem defect_first :
    Tendsto (fun r : ℝ => r*(1-resonanceMinus r)) atTop (𝓝 0) := by
  have h := defect_scaled.mul tendsto_inv_atTop_zero
  apply (show Tendsto (fun r : ℝ => r^2*(1-resonanceMinus r)*r⁻¹) atTop
      (𝓝 0) by simpa using h).congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with r hr
  field_simp [hr.ne']

private theorem defect_cubic :
    Tendsto (fun r : ℝ => r^3*(1-resonanceMinus r)-r/2) atTop (𝓝 0) := by
  let L := fun r => (2*resonanceMinus r+1)/(2*(1+resonanceMinus r))
  have hL : Tendsto L atTop (𝓝 (3/4)) := by
    unfold L
    convert ((resonanceMinus_tendsto_one.const_mul 2).add_const 1).div
      ((resonanceMinus_tendsto_one.const_add 1).const_mul 2) (by norm_num) using 1; norm_num
  have h := defect_first.neg.mul hL
  apply (show Tendsto (fun r => -(r*(1-resonanceMinus r))*L r) atTop
      (𝓝 0) by simpa using h).congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with r hr
  have hB : 0 ≤ resonanceMinus r := by unfold resonanceMinus radialResonanceMinus bubble; positivity
  symm
  calc
    _ = r*(resonanceMinus r^2/(1+resonanceMinus r)-1/2) := by rw [← defect_exact r hr]; ring
    _ = _ := by unfold L; field_simp [show 1+resonanceMinus r ≠ 0 by positivity]; ring

private theorem potential_exact (r : ℝ) : r^4*potential r = 3*resonanceMinus r^4 := by
  unfold potential
  rw [resonanceMinus_def, mul_pow, show bubble r ^ 4 = (bubble r ^ 2)^2 by ring,bubble_sq,inv_pow]
  ring

private theorem potential_limit :
    Tendsto (fun r : ℝ => r^4*potential r) atTop (𝓝 3) := by
  simpa only [potential_exact, one_pow, mul_one] using (resonanceMinus_tendsto_one.pow 4).const_mul 3

private theorem potential_remainder :
    Tendsto (fun r : ℝ => r*(r^4*potential r-3)) atTop (𝓝 0) := by
  have hPol := ((resonanceMinus_tendsto_one.pow 3).add (resonanceMinus_tendsto_one.pow 2)).add
    resonanceMinus_tendsto_one |>.add_const 1
  have ht := (defect_first.neg.mul hPol).const_mul 3
  have ht' : Tendsto (fun r => 3*(-(r*(1-resonanceMinus r))*
      (resonanceMinus r^3+resonanceMinus r^2+resonanceMinus r+1))) atTop (𝓝 0) := by
    simpa using ht
  apply ht'.congr'
  filter_upwards with r
  rw [potential_exact]
  ring

/-- The exact exterior source identity and the nonlocal limit, together with
the already established slope of the same Green representative, imply the
cubic source limit. The nonlocal limit is still a separate obligation. -/
theorem reconstructed_actual_cubic_source (a g : ℝ → ℝ) (ω ell : ℝ)
    (hg : Integrable g halfLineMeasure)
    (hm : Integrable (fun t => t*g t) halfLineMeasure)
    (hExterior : ∀ᶠ r in atTop,
      a r = -ω/2*r^2+ell*r-5*ω*Real.log r+halfLineMinGreen g r)
    (hSourceIdentity : ∀ᶠ r in atTop,
      g r = ω*resonanceMinus r + 3*potential r*a r + nonlocalApply a r - ω + 5*ω/r^2)
    (hNonlocal : Tendsto (fun r => r^3*nonlocalApply a r) atTop
      (𝓝 (-2*hartreeKappa*ω*Real.pi^3))) :
    Tendsto (fun r => r^3*g r) atTop (𝓝 (9*ell-2*hartreeKappa*ω*Real.pi^3)) := by
  have hlin := reconstructed_real_affine_slope a g ω ell hg hm hExterior
  have hV := ((potential_limit.mul hlin).const_mul 3).sub
    (potential_remainder.const_mul (3*ω/2))
  have h := ((defect_cubic.const_mul (-ω)).add hV).add hNonlocal
  have h' : Tendsto (fun r => -ω*(r^3*(1-resonanceMinus r)-r/2) +
      (3*(r^4*potential r*((a r+ω/2*r^2)/r)) -
      (3*ω/2)*(r*(r^4*potential r-3))) + r^3*nonlocalApply a r)
      atTop (𝓝 (9*ell-2*hartreeKappa*ω*Real.pi^3)) := by
    convert h using 1; ring
  apply h'.congr'
  filter_upwards [hSourceIdentity,eventually_gt_atTop (0:ℝ)] with r he hr
  rw [he]
  field_simp [hr.ne']
  ring

#print axioms reconstructed_actual_cubic_source
end HBL.V7.DirichletGreenActualCubicSource
