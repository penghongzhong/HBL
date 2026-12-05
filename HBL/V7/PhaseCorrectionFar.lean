import HBL.V7.PhaseCorrectionOrigin
import Mathlib.Tactic
import Mathlib.Analysis.Real.Pi.Bounds

/-!
Quantitative far-field expansion of the v7 explicit first phase
correction, including the logarithmic coefficient and the -1/8 term.
All estimates are proved for r >= 1 with a uniform numerical constant.
-/
noncomputable section
open Set Filter Topology
namespace HBL.V7.Phase

theorem inverse_root_fourth_error (t : ℝ) :
    |(root t)⁻¹ - 1 + t^2/2| ≤ t^4 := by
  have hp := root_pos t
  have hs := root_sq t
  have h1 : 1 ≤ root t := by nlinarith [sq_nonneg t]
  have hden : 0 < root t*(root t+1) := by positivity
  have hsub : root t-1 ≤ t^2 := by nlinarith [sq_nonneg (root t-1)]
  have he : (root t)⁻¹-1+t^2/2 =
      t^2*((root t-1)*(root t+2))/(2*root t*(root t+1)) := by
    field_simp [hp.ne',show root t+1 ≠ 0 by positivity]
    ring_nf
    simp only [root_sq]
    ring
  rw [he,abs_of_nonneg (div_nonneg
    (mul_nonneg (sq_nonneg t) (mul_nonneg (sub_nonneg.mpr h1) (by positivity)))
    (by positivity))]
  apply (div_le_iff₀ (by positivity : 0 < 2*root t*(root t+1))).2
  have hq : root t+2 ≤ 2*root t*(root t+1) := by
    nlinarith [sq_nonneg (root t-1)]
  have hmul : (root t-1)*(root t+2) ≤ t^2*(2*root t*(root t+1)) := by
    exact (mul_le_mul_of_nonneg_right hsub (by positivity)).trans
      (mul_le_mul_of_nonneg_left hq (sq_nonneg t))
  have hmul2 := mul_le_mul_of_nonneg_left hmul (sq_nonneg t)
  nlinarith

theorem atan_linear_error (t : ℝ) (ht : 0 ≤ t) (ht1 : t ≤ 1) :
    |Real.arctan t-t| ≤ 2*t^3 := by
  have h := atan_cubic_error t ht
  have hpow : t^5 ≤ t^3 := by
    have h2 : t^2 ≤ 1 := by nlinarith
    calc
      t^5 = t^3*t^2 := by ring
      _ ≤ t^3*1 := mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = t^3 := by ring
  have htri := abs_add_le (Real.arctan t-t+t^3/3) (-(t^3/3))
  rw [show Real.arctan t-t+t^3/3+ -(t^3/3) = Real.arctan t-t by ring,
      abs_neg,abs_of_nonneg (by positivity : 0 ≤ t^3/3)] at htri
  linarith [pow_nonneg ht 3]

theorem Qregular_far_error (r : ℝ) (hr : 1 ≤ r) :
    |Qregular r-(r^2/4-Real.pi/2*r+2*Real.log r)| ≤ 8/r := by
  have hr0 : 0 < r := zero_lt_one.trans_le hr
  let t : ℝ := r⁻¹
  have ht : 0 < t := inv_pos.mpr hr0
  have ht1 : t ≤ 1 := by
    dsimp [t]
    rw [← one_div]
    exact (div_le_iff₀ hr0).2 (by simpa using hr)
  have hatan := Real.arctan_inv_of_pos hr0
  change Real.arctan t = Real.pi/2-Real.arctan r at hatan
  have hlog : Real.log (1+r^2) =
      2*Real.log r+Real.log (1+t^2) := by
    have he : (1+r^2 : ℝ) = r^2*(1+t^2) := by
      dsimp [t]
      field_simp [hr0.ne']
      ring
    rw [he,Real.log_mul (by positivity : r^2 ≠ 0)
      (by positivity : 1+t^2 ≠ 0),Real.log_pow]
    push_cast
    ring
  have hEq : Qregular r-(r^2/4-Real.pi/2*r+2*Real.log r) =
      (Real.arctan t-t)/t + Real.log (1+t^2) + Real.arctan r*t := by
    rw [Qregular_eq hr0.ne',Q,hlog]
    have hrec : r*t=1 := by dsimp [t]; field_simp
    have he : Real.arctan t = Real.pi/2-Real.arctan r := hatan
    rw [he]
    dsimp [t]
    field_simp [hr0.ne']
    ring
  have ha : |(Real.arctan t-t)/t| ≤ 2*t^2 := by
    rw [abs_div,abs_of_pos ht]
    apply (div_le_iff₀ ht).2
    have h := atan_linear_error t ht.le ht1
    convert h using 1
    ring
  have hl : |Real.log (1+t^2)| ≤ t^2 := by
    rw [abs_of_nonneg (Real.log_nonneg (by nlinarith [sq_nonneg t]))]
    have h := Real.log_le_sub_one_of_pos (show 0 < 1+t^2 by positivity)
    linarith
  have hb : |Real.arctan r*t| ≤ (Real.pi/2)*t := by
    have hpos : 0 ≤ Real.arctan r := by
      rw [← Real.arctan_zero]
      exact Real.arctan_le_arctan_iff.mpr hr0.le
    rw [abs_of_nonneg (mul_nonneg hpos ht.le)]
    exact mul_le_mul_of_nonneg_right (Real.arctan_lt_pi_div_two r).le ht.le
  have htri1 := abs_add_le ((Real.arctan t-t)/t+Real.log (1+t^2)) (Real.arctan r*t)
  have htri2 := abs_add_le ((Real.arctan t-t)/t) (Real.log (1+t^2))
  have hsq : t^2 ≤ t := by nlinarith [mul_nonneg ht.le (sub_nonneg.mpr ht1)]
  have hp := Real.pi_lt_four
  have hpt : (Real.pi/2)*t ≤ 2*t :=
    mul_le_mul_of_nonneg_right (by linarith) ht.le
  rw [hEq]
  have hbound : |(Real.arctan t-t)/t + Real.log (1+t^2) + Real.arctan r*t| ≤ 8*t := by
    linarith
  exact hbound.trans (le_of_eq (by dsimp [t]; ring))

theorem Bregular_far_expansion (β r : ℝ) (hr : 1 ≤ r) :
    |Bregular β r-β*(r/4-Real.pi/2+(2*Real.log r-1/8)/r)| ≤
      16 * |β| / r^2 := by
  have hr0 : 0 < r := zero_lt_one.trans_le hr
  let t : ℝ := r⁻¹
  let h : ℝ := (root t)⁻¹
  let e : ℝ := Qregular r-(r^2/4-Real.pi/2*r+2*Real.log r)
  have ht : 0 < t := inv_pos.mpr hr0
  have ht1 : t ≤ 1 := by
    dsimp [t]; rw [← one_div]; exact (div_le_iff₀ hr0).2 (by simpa using hr)
  obtain ⟨hh0,hh1,hherr⟩ := inverse_root_bounds t
  have h4 : |h-1+t^2/2| ≤ t^4 := inverse_root_fourth_error t
  have he : |e| ≤ 8*t := by
    have hE := Qregular_far_error r hr
    dsimp [e,t]
    simpa only [div_eq_mul_inv] using hE
  have hroot : (root r)⁻¹ = t*h := by
    rw [root_factor r hr0]
    change (r * root t)⁻¹ = t*h
    rw [mul_inv_rev]
    exact mul_comm _ _
  let z : ℝ := (h-1+t^2/2)/(4*t) - (Real.pi/2)*(h-1) +
    2*t*(h-1)*Real.log r + h*t*e
  have hEq : Bregular β r-β*(r/4-Real.pi/2+(2*Real.log r-1/8)/r) = β*z := by
    rw [Bregular,hroot]
    dsimp [z,e,t]
    field_simp [hr0.ne']
    ring
  have hA : |(h-1+t^2/2)/(4*t)| ≤ t^2/4 := by
    rw [abs_div,abs_of_pos (by positivity : 0 < 4*t)]
    apply (div_le_iff₀ (by positivity : 0 < 4*t)).2
    have hpow : t^4 ≤ t^3 := by
      rw [pow_succ]
      simpa only [mul_one] using mul_le_mul_of_nonneg_left ht1 (pow_nonneg ht.le 3)
    exact h4.trans (hpow.trans (le_of_eq (by ring)))
  have hB : |(Real.pi/2)*(h-1)| ≤ 2*t^2 := by
    rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ Real.pi/2)]
    have hp : Real.pi/2 ≤ 2 := by linarith [Real.pi_lt_four]
    exact (mul_le_mul_of_nonneg_left hherr (by positivity)).trans
      (mul_le_mul_of_nonneg_right hp (sq_nonneg t))
  have hlog0 : 0 ≤ Real.log r := Real.log_nonneg hr
  have hlog : t*Real.log r ≤ 1 := by
    have hle := Real.log_le_self hr0.le
    dsimp [t]
    rw [mul_comm,← div_eq_mul_inv]
    exact (div_le_iff₀ hr0).2 (by simpa using hle)
  have hC : |2*t*(h-1)*Real.log r| ≤ 2*t^2 := by
    rw [abs_mul,abs_mul,abs_of_nonneg (by positivity : 0 ≤ 2*t),abs_of_nonneg hlog0]
    have hm : 2*t* |h-1| ≤ 2*t*t^2 :=
      mul_le_mul_of_nonneg_left hherr (by positivity)
    calc
      _ ≤ (2*t*t^2)*Real.log r := mul_le_mul_of_nonneg_right hm hlog0
      _ = 2*t^2*(t*Real.log r) := by ring
      _ ≤ 2*t^2*1 := mul_le_mul_of_nonneg_left hlog (by positivity)
      _ = _ := by ring
  have hD : |h*t*e| ≤ 8*t^2 := by
    have ht0 : 0 ≤ h*t := mul_nonneg hh0 ht.le
    rw [abs_mul,abs_of_nonneg ht0]
    calc
      _ ≤ (h*t)*(8*t) := mul_le_mul_of_nonneg_left he ht0
      _ ≤ (1*t)*(8*t) := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hh1 ht.le) (by positivity)
      _ = _ := by ring
  have hz : |z| ≤ 16*t^2 := by
    unfold z
    have ha := abs_add_le ((h-1+t^2/2)/(4*t)-(Real.pi/2)*(h-1)+
      2*t*(h-1)*Real.log r) (h*t*e)
    have hb := abs_add_le ((h-1+t^2/2)/(4*t)-(Real.pi/2)*(h-1))
      (2*t*(h-1)*Real.log r)
    have hc := abs_add_le ((h-1+t^2/2)/(4*t)) (-((Real.pi/2)*(h-1)))
    rw [← sub_eq_add_neg,abs_neg] at hc
    linarith [sq_nonneg t]
  rw [hEq,abs_mul]
  calc
    _ ≤ |β| *(16*t^2) := mul_le_mul_of_nonneg_left hz (abs_nonneg β)
    _ = _ := by dsimp [t]; field_simp [hr0.ne']

#print axioms inverse_root_fourth_error
#print axioms atan_linear_error
#print axioms Qregular_far_error
#print axioms Bregular_far_expansion
end HBL.V7.Phase
