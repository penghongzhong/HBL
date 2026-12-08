import HBL.TypeIIDynamicSelection.PhaseFirstCorrectorODE
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic

/-! Fixed-rate exterior germ. In the physical radius the conjugated free
equation has a degree-two solution with exactly the tail forced by the
first imaginary Hartree correction at concentration length tau squared. -/
noncomputable section
open Filter Set
open scoped Topology
namespace HBL.TypeIIDynamicSelection.PolynomialOuterMatch
open HBL.Modulation HBL.Modulation.Monopole PhaseFirstCorrectorODE

/-- Real and imaginary components of the outer conjugated field r u. -/
def outer (τ r : ℝ) : ℝ × ℝ := (τ,r^2/2)

/-- In remaining physical time the free equation for r u is -i ∂τ + ∂rr.
The two components vanish exactly, including on the moving matching region. -/
theorem exact_outer_equation (τ r : ℝ) :
    deriv (fun t => (outer t r).2) τ + deriv (deriv (fun x => (outer τ x).1)) r = 0 ∧
    -(deriv (fun t => (outer t r).1) τ) + deriv (deriv (fun x => (outer τ x).2)) r = 0 := by
  have h : deriv (fun x : ℝ => x^2/2) = id := by
    funext x
    have h1 := ((hasDerivAt_id' x).pow 2).div_const 2
    simp [h1.deriv]
  simp [outer,h]

private theorem bubble_defect (r : ℝ) (hr : 1 ≤ r) :
    |bubble r - 1/r| ≤ 1/r^3 := by
  let d := Real.sqrt (1+r^2)
  have hd : 0 < d := Real.sqrt_pos.mpr (by positivity)
  have hd2 : d^2 = 1+r^2 := Real.sq_sqrt (by positivity)
  have hrd : r ≤ d := by nlinarith
  have hp : 0 < r := zero_lt_one.trans_le hr
  change |d⁻¹ - 1/r| ≤ 1/r^3
  have hh : d⁻¹ ≤ 1/r := (le_div_iff₀ hp).mpr (by
    rw [mul_comm, ← div_eq_mul_inv]; exact (div_le_one hd).mpr hrd)
  rw [abs_of_nonpos (sub_nonpos.mpr hh),neg_sub]
  have hh' : 1/r - d⁻¹ = 1/(r*d*(d+r)) := by
    have hA : (d-r)*(d+r) = 1 := by nlinarith [hd2]
    have hdr : d+r ≠ 0 := by positivity
    field_simp [hd.ne',hp.ne',hdr]
    linear_combination (r*d)*hA
  rw [hh']
  apply one_div_le_one_div_of_le (by positivity)
  calc
    r^3 = (r*r)*r := by ring
    _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_left hrd hp.le)
      (by linarith only [hd.le] : r ≤ d+r) hp.le (by positivity)

private theorem log_le_linear (r : ℝ) (hr : 1 ≤ r) : Real.log (1+r^2) ≤ 2*r := by
  have h := Real.log_le_log (by positivity : 0 < 1+r^2) (show 1+r^2 ≤ (1+r)^2 by nlinarith)
  rw [Real.log_pow] at h
  have h2 := Real.log_le_sub_one_of_pos (by linarith : 0 < 1+r)
  norm_num at h
  linarith

/-- Uniform absolute control of the first phase after subtracting its
linear tail. No differentiability estimates or outer hypothesis are input. -/
theorem first_phase_linear_error (r : ℝ) (hr : 1 ≤ r) :
    |firstPhaseCorrector r - r/4| ≤ 5 + Real.pi := by
  have hp : 0 < r := zero_lt_one.trans_le hr
  have hd := bubble_defect r hr
  have wb : 0 ≤ bubble r := by unfold bubble; positivity
  have wb1 : bubble r ≤ 1/r := by
    unfold bubble
    rw [one_div]
    exact (inv_le_inv₀ (Real.sqrt_pos.mpr (by positivity)) hp).mpr
      ((Real.le_sqrt hp.le (by positivity)).mpr (by nlinarith))
  have br : bubble r * r ≤ 1 := (le_div_iff₀ hp).mp wb1
  have w1 : bubble r ≤ 1 := by nlinarith [mul_nonneg wb (sub_nonneg.mpr hr)]
  have hA : |Real.arctan r| ≤ Real.pi/2 := (abs_le.mpr
    ⟨by linarith [Real.neg_pi_div_two_lt_arctan r],(Real.arctan_lt_pi_div_two r).le⟩)
  have lead : |bubble r*(r^2/4) - r/4| ≤ 1 := by
    rw [show bubble r*(r^2/4)-r/4 = (bubble r-1/r)*(r^2/4) by field_simp; ring,
      abs_mul,abs_of_nonneg (by positivity : 0 ≤ r^2/4)]
    calc
      _ ≤ 1/r^3*(r^2/4) := mul_le_mul_of_nonneg_right hd (by positivity)
      _ = 1/(4*r) := by field_simp; ring
      _ ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
  have termA : |bubble r*(r*Real.arctan r)| ≤ Real.pi/2 := by
    rw [← mul_assoc,abs_mul,abs_of_nonneg (mul_nonneg wb hp.le)]
    exact (mul_le_mul br hA (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  have termL : |bubble r*Real.log (1+r^2)| ≤ 2 := by
    rw [abs_of_nonneg (mul_nonneg wb (Real.log_nonneg (by nlinarith [sq_nonneg r])))]
    nlinarith [mul_le_mul_of_nonneg_left (log_le_linear r hr) wb]
  have termD : |bubble r*(Real.arctan r / r)| ≤ Real.pi/2 := by
    rw [abs_mul,abs_of_nonneg wb,abs_div,abs_of_pos hp]
    have hid : |Real.arctan r| / r ≤ Real.pi/2 := (div_le_iff₀ hp).mpr (hA.trans
      (le_mul_of_one_le_right (by positivity) hr))
    exact (mul_le_mul w1 hid (by positivity) zero_le_one).trans_eq (one_mul _)
  rw [firstPhaseCorrector,if_neg hp.ne']
  have idd : bubble r*(r^2/4-r*Real.arctan r+Real.log (1+r^2)+Real.arctan r/r-1)-r/4 =
      (bubble r*(r^2/4)-r/4) - bubble r*(r*Real.arctan r) + bubble r*Real.log (1+r^2) +
       bubble r*(Real.arctan r/r) - bubble r := by ring
  rw [idd,abs_le]
  obtain ⟨la,lb⟩ := abs_le.mp lead
  obtain ⟨aa,ab⟩ := abs_le.mp termA
  obtain ⟨ca,cb⟩ := abs_le.mp termL
  obtain ⟨da,db⟩ := abs_le.mp termD
  constructor <;> linarith

/-- Matching to the physical free field tau/r + i*r/2 on the complete
moving set r >= tau^2; both errors are quantitative. -/
theorem physical_matching {τ r : ℝ} (hτ : 0 < τ) (hr : τ^2 ≤ r) :
    |bubble (r/τ^2) / τ - τ/r| ≤ τ^5/r^3 ∧
    |2*τ^2*firstPhaseCorrector (r/τ^2) - r/2| ≤ 2*(5+Real.pi)*τ^2 := by
  have hr0 : 0 < r := lt_of_lt_of_le (sq_pos_of_pos hτ) hr
  have hR : 1 ≤ r/τ^2 := (one_le_div (by positivity)).mpr hr
  constructor
  · calc
      _ = |(bubble (r/τ^2)-1/(r/τ^2))/τ| := by congr 1; field_simp; ring
      _ ≤ (1/(r/τ^2)^3)/τ := by
        rw [abs_div,abs_of_pos hτ]
        exact div_le_div_of_nonneg_right (bubble_defect _ hR) hτ.le
      _ = _ := by field_simp; ring
  · have h := mul_le_mul_of_nonneg_left (first_phase_linear_error _ hR) (show 0 ≤ 2*τ^2 by positivity)
    calc
      _ = |(2*τ^2)*(firstPhaseCorrector (r/τ^2) - (r/τ^2)/4)| := by congr 1; field_simp; ring
      _ = 2*τ^2*|firstPhaseCorrector (r/τ^2) - (r/τ^2)/4| := by rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ 2*τ^2)]
      _ ≤ _ := h.trans_eq (by ring)

#print axioms exact_outer_equation
#print axioms first_phase_linear_error
#print axioms physical_matching
end HBL.TypeIIDynamicSelection.PolynomialOuterMatch
