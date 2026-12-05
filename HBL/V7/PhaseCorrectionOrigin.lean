import HBL.V7.PhaseCorrectionEndpoints
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic

/-! Quantitative origin expansion of the explicit first phase correction.
The proof uses bounded derivatives of the elementary Taylor remainders,
rather than any unproved asymptotic differentiation. -/
noncomputable section
open Set Filter Topology
namespace HBL.V7.Phase

theorem atan_cubic_error (r : ℝ) (hr : 0 ≤ r) :
    |Real.arctan r-r+r^3/3| ≤ r^5 := by
  let f : ℝ → ℝ := fun x => Real.arctan x-x+x^3/3
  let d : ℝ → ℝ := fun x => x^4/(1+x^2)
  have hd (x : ℝ) : HasDerivAt f (d x) x := by
    have h := ((Real.hasDerivAt_arctan x).sub (hasDerivAt_id x)).add
      (((hasDerivAt_id x).pow 3).div_const 3)
    convert h using 1
    · rfl
    · simp only [d,id_eq]
      norm_num
      field_simp [show (1+x^2 : ℝ) ≠ 0 by positivity]
      ring
  have hbound (x : ℝ) (hx : x ∈ Ico 0 r) : ‖d x‖ ≤ r^4 := by
    unfold d
    rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)]
    apply (div_le_iff₀ (by positivity : 0 < 1+x^2)).2
    have hp : x^4 ≤ r^4 := pow_le_pow_left₀ hx.1 hx.2.le 4
    calc
      x^4 ≤ r^4 := hp
      _ ≤ r^4*(1+x^2) := by
        nlinarith [mul_nonneg (pow_nonneg hr 4) (sq_nonneg x)]
  have h := norm_image_sub_le_of_norm_deriv_le_segment'
    (f := f) (f' := d) (a := 0) (b := r) (C := r^4)
    (fun x _ => (hd x).hasDerivWithinAt) hbound r ⟨hr,le_rfl⟩
  have h0 : f 0 = 0 := by simp [f]
  rw [h0,sub_zero,Real.norm_eq_abs] at h
  simpa only [f,sub_zero,pow_succ] using h

theorem log_quadratic_error (r : ℝ) :
    |Real.log (1+r^2)-r^2| ≤ r^4 := by
  have hp : 0 < (1+r^2 : ℝ) := by positivity
  have hu := Real.log_le_sub_one_of_pos hp
  have hl := Real.one_sub_inv_le_log_of_pos hp
  have hb : r^2-r^4 ≤ 1-(1+r^2)⁻¹ := by
    have h : (1+r^2 : ℝ) ≠ 0 := hp.ne'
    apply sub_nonneg.mp
    rw [show 1-(1+r^2)⁻¹-(r^2-r^4) = r^6/(1+r^2) by
      field_simp [h]; ring]
    positivity
  exact abs_le.mpr ⟨by linarith,by linarith [show 0 ≤ r^4 by positivity]⟩

theorem Qregular_origin_error (r : ℝ) (hr : 0 < r) (hr1 : r ≤ 1) :
    |Qregular r+r^2/12| ≤ 4*r^4 := by
  let e := Real.arctan r-r+r^3/3
  let l := Real.log (1+r^2)-r^2
  have he : |e| ≤ r^5 := atan_cubic_error r hr.le
  have hl : |l| ≤ r^4 := log_quadratic_error r
  have hd : |e/r| ≤ r^4 := by
    rw [abs_div,abs_of_pos hr]
    apply (div_le_iff₀ hr).2
    simpa only [pow_succ] using he
  have hm : |r*e| ≤ r^4 := by
    rw [abs_mul,abs_of_pos hr]
    have h1 : r*r^5 ≤ r^5 := by
      simpa only [one_mul] using
        mul_le_mul_of_nonneg_right hr1 (pow_nonneg hr.le 5)
    have h2 : r^5 ≤ r^4 := by
      rw [pow_succ]
      simpa only [mul_one] using
        mul_le_mul_of_nonneg_left hr1 (pow_nonneg hr.le 4)
    exact (mul_le_mul_of_nonneg_left he hr.le).trans (h1.trans h2)
  have hEq : Qregular r+r^2/12 = r^4/3-r*e+l+e/r := by
    rw [Qregular_eq hr.ne']
    unfold Q e l
    field_simp [hr.ne']
    ring
  rw [hEq]
  have habs : |r^4/3-r*e+l+e/r| ≤
      r^4/3+|r*e|+|l|+|e/r| := by
    have h1 := abs_add_le (r^4/3-r*e+l) (e/r)
    have h2 := abs_add_le (r^4/3-r*e) l
    have h3 := abs_add_le (r^4/3) (-(r*e))
    rw [← sub_eq_add_neg,abs_neg,abs_of_nonneg (by positivity : 0 ≤ r^4/3)] at h3
    linarith
  exact habs.trans (by linarith [pow_nonneg hr.le 4])

theorem inverse_root_bounds (r : ℝ) :
    0 ≤ (root r)⁻¹ ∧ (root r)⁻¹ ≤ 1 ∧ |(root r)⁻¹-1| ≤ r^2 := by
  have hpos := root_pos r
  have hs := root_sq r
  have h1 : 1 ≤ root r := by nlinarith [sq_nonneg r]
  have hi : (root r)⁻¹ ≤ 1 := by
    rw [← one_div]
    exact (div_le_iff₀ hpos).2 (by simpa using h1)
  refine ⟨inv_nonneg.mpr hpos.le,hi,?_⟩
  rw [abs_of_nonpos (sub_nonpos.mpr hi)]
  have hEq : -((root r)⁻¹-1) = (root r-1)/root r := by
    field_simp [hpos.ne']
    ring
  rw [hEq]
  apply (div_le_iff₀ hpos).2
  have hh : root r-1 ≤ r^2 := by nlinarith [sq_nonneg (root r-1)]
  exact hh.trans (by nlinarith [mul_nonneg (sq_nonneg r) (sub_nonneg.mpr h1)])

theorem Bregular_origin_expansion (β r : ℝ) (hr : 0 < r) (hr1 : r ≤ 1) :
    |Bregular β r+β*r^2/12| ≤ 5 * |β| * r^4 := by
  have hQ := Qregular_origin_error r hr hr1
  obtain ⟨hw0,hw1,hwerr⟩ := inverse_root_bounds r
  have he : Bregular β r+β*r^2/12 =
      β*((root r)⁻¹*(Qregular r+r^2/12)-
        ((root r)⁻¹-1)*(r^2/12)) := by unfold Bregular; ring
  rw [he,abs_mul]
  have ha := abs_add_le ((root r)⁻¹*(Qregular r+r^2/12))
    (-(((root r)⁻¹-1)*(r^2/12)))
  rw [← sub_eq_add_neg,abs_neg,abs_mul,abs_mul,abs_of_nonneg hw0,
    abs_of_nonneg (by positivity : 0 ≤ r^2/12)] at ha
  have hA : (root r)⁻¹ * |Qregular r+r^2/12| ≤ 4*r^4 := by
    calc
      _ ≤ 1 * |Qregular r+r^2/12| :=
        mul_le_mul_of_nonneg_right hw1 (abs_nonneg _)
      _ ≤ _ := by simpa only [one_mul] using hQ
  have hB : |(root r)⁻¹-1| * (r^2/12) ≤ r^4/12 := by
    calc
      _ ≤ r^2*(r^2/12) := mul_le_mul_of_nonneg_right hwerr (by positivity)
      _ = _ := by ring
  have ht : |(root r)⁻¹*(Qregular r+r^2/12)-
      ((root r)⁻¹-1)*(r^2/12)| ≤ 5*r^4 :=
    ha.trans (by linarith [pow_nonneg hr.le 4])
  calc
    _ ≤ |β| * (5*r^4) := mul_le_mul_of_nonneg_left ht (abs_nonneg β)
    _ = _ := by ring

#print axioms atan_cubic_error
#print axioms log_quadratic_error
#print axioms Qregular_origin_error
#print axioms Bregular_origin_expansion
end HBL.V7.Phase
