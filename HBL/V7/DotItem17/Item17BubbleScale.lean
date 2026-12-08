import HBL.V7.DotItem16.Item16Original
import HBL.V7.DotItem17.Item17TailPrimitives

noncomputable section
open Set MeasureTheory Filter
open scoped Topology
namespace HBL.V7.Item17Reuse
open HBL.Modulation HBL.Modulation.AffineTail HBL.Modulation.Monopole HBL.V7.Item16Reuse

def wB (r : ℝ) : ℝ := r * bubble r

theorem wB_tendsto : Tendsto wB atTop (𝓝 1) := weightedBubble_atTop

theorem wB_sq (r : ℝ) : wB r ^ 2 = r^2 / (1+r^2) := by
  unfold wB
  rw [mul_pow, bubble_sq]
  rfl

theorem phase_defect_scaled_exact (r : ℝ) (hr : 0 < r) :
    r^2*(1-wB r) = wB r^2/(1+wB r) := by
  have hB : 0 ≤ wB r := by unfold wB bubble; positivity
  have he := (div_eq_iff (show 1+r^2 ≠ 0 by positivity)).1 (wB_sq r).symm
  apply (eq_div_iff (show 1+wB r ≠ 0 by positivity)).2
  calc
    _ = r^2-r^2*wB r^2 := by ring
    _ = _ := by linarith

theorem phase_defect_scaled : Tendsto (fun r : ℝ => r^2*(1-wB r)) atTop (𝓝 (1/2)) := by
  have h := (wB_tendsto.pow 2).div (wB_tendsto.const_add 1) (by norm_num)
  apply (show Tendsto (fun r => wB r^2/(1+wB r)) atTop (𝓝 (1/2)) by convert h using 1; norm_num).congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with r hr
  exact (phase_defect_scaled_exact r hr).symm

theorem phase_defect_first : Tendsto (fun r : ℝ => r*(1-wB r)) atTop (𝓝 0) := by
  have h := phase_defect_scaled.mul tendsto_inv_atTop_zero
  apply (show Tendsto (fun r : ℝ => r^2*(1-wB r)*r⁻¹) atTop (𝓝 0) by simpa using h).congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with r hr
  field_simp [hr.ne']

theorem phase_defect_cubic_remainder :
    Tendsto (fun r : ℝ => r^3*(1-wB r) - r/2) atTop (𝓝 0) := by
  let L := fun r => (2*wB r+1)/(2*(1+wB r))
  have hL : Tendsto L atTop (𝓝 (3/4)) := by
    unfold L
    convert ((wB_tendsto.const_mul 2).add_const 1).div
      ((wB_tendsto.const_add 1).const_mul 2) (by norm_num) using 1; norm_num
  have h := phase_defect_first.neg.mul hL
  apply (show Tendsto (fun r => -(r*(1-wB r))*L r) atTop (𝓝 0) by simpa using h).congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with r hr
  have hB : 0 ≤ wB r := by unfold wB bubble; positivity
  have he := phase_defect_scaled_exact r hr
  symm
  calc
    _ = r*(wB r^2/(1+wB r) - 1/2) := by rw [← he]; ring
    _ = _ := by unfold L; field_simp [show 1+wB r ≠ 0 by positivity]; ring

theorem potential_four_exact (r : ℝ) : r^4 * potential r = 3*wB r^4 := by
  unfold potential wB
  rw [mul_pow, show bubble r ^ 4 = (bubble r ^ 2)^2 by ring,bubble_sq,inv_pow]
  ring

theorem potential_four_limit :
    Tendsto (fun r : ℝ => r^4*potential r) atTop (𝓝 3) := by
  simpa only [potential_four_exact, one_pow, mul_one] using (wB_tendsto.pow 4).const_mul 3

theorem potential_fifth_remainder :
    Tendsto (fun r : ℝ => r*(r^4*potential r-3)) atTop (𝓝 0) := by
  have hPol := ((wB_tendsto.pow 3).add (wB_tendsto.pow 2)).add wB_tendsto |>.add_const 1
  have ht := (phase_defect_first.neg.mul hPol).const_mul 3
  have ht' : Tendsto (fun r => 3*(-(r*(1-wB r))*(wB r^3+wB r^2+wB r+1))) atTop (𝓝 0) := by
    simpa using ht
  apply ht'.congr'
  filter_upwards with r
  rw [potential_four_exact]
  ring

#print axioms phase_defect_cubic_remainder
#print axioms potential_fifth_remainder
end HBL.V7.Item17Reuse
