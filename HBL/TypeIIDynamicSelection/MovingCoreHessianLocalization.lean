import HBL.TypeIIDynamicSelection.MovingPhaseCorePotential
import HBL.MonopoleFredholmDecay

/-! Comparison of the full complex Hartree Hessian for the two actual appendix
cores on tests supported in a fixed positive-radius ball. The part of the
quartic background density outside that ball remains in the expression. -/
noncomputable section
open Set MeasureTheory
namespace HBL.TypeIIDynamicSelection.MovingCoreHessianLocalization
open HBL.Modulation HBL.Modulation.AffineTail HBL.Modulation.Monopole
open MovingPhaseCorePotential

private theorem field_agrees {L R b x : ℝ} (hL : 1 ≤ L) (hLR : L ≤ R)
    (hx : 0 < x) (hxL : x ≤ L) : field R b x = field L b x := by
  have h0L : 0 < L := by linarith
  have h0R : 0 < R := h0L.trans_le hLR
  simp only [field, core, abs_of_pos hx,
    cutoff_zero_of_le_one _ ((div_le_one h0L).2 hxL),
    cutoff_zero_of_le_one _ ((div_le_one h0R).2 (hxL.trans hLR))]

/-- Exact full-Hessian localization. The prefactor is an actual potential
difference and thus retains the distant quartic density. -/
theorem full_hessian_localization (h : ℝ → ℂ) {L R b r : ℝ}
    (hL : 1 ≤ L) (hLR : L ≤ R) (hr : 0 < r) (hrL : r ≤ L)
    (hoff : ∀ x, L < x → h x = 0) :
    actualHartreeComplexLinearization (field R b) h r -
        actualHartreeComplexLinearization (field L b) h r =
      ((radialHartreePotential (fun x => ‖field R b x‖^4) r -
        radialHartreePotential (fun x => ‖field L b x‖^4) r : ℝ) : ℂ) *
        actualHartreeComplexCubicLinear (field L b r) (h r) := by
  have eqRow :
      radialHartreePotential (fun x => actualHartreeComplexDensityLinear (field R b x) (h x)) r =
      radialHartreePotential (fun x => actualHartreeComplexDensityLinear (field L b x) (h x)) r := by
    unfold radialHartreePotential
    congr 1
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioi] with x hx
    by_cases hxL : x ≤ L
    · rw [field_agrees hL hLR hx hxL]
    · simp [hoff x (lt_of_not_ge hxL), actualHartreeComplexDensityLinear, actualHartreeComplexRealPair]
  unfold actualHartreeComplexLinearization
  rw [eqRow, field_agrees hL hLR hr hrL, Complex.ofReal_sub]
  ring

/-- Uniform local test-to-output estimate for the full moving/static Hessian
difference: any complex input, both output components, including overlap. -/
theorem full_hessian_localization_gain (h : ℝ → ℂ) {s L R b r : ℝ}
    (hs : 0 < s) (hL : 1 ≤ L) (hLR : L ≤ R) (hwin : R^2 ≤ s)
    (hb : |b| ≤ 1/s) (hr : 0 < r) (hrL : r ≤ L) (hoff : ∀ x, L < x → h x = 0) :
    ‖actualHartreeComplexLinearization (field R b) h r -
      actualHartreeComplexLinearization (field L b) h r‖ ≤
        1468800 / (s * Real.sqrt s) * ‖h r‖ := by
  have hR := hL.trans hLR
  have hRpos : 0 < R := by linarith
  have hLpos : 0 < L := by linarith
  have hLwin := (pow_le_pow_left₀ hLpos.le hLR 2).trans hwin
  have hrow (T : ℝ) (hT : 1 ≤ T) (hTw : T^2 ≤ s) :
      |radialHartreePotential (fun x => ‖field T b x‖^4) r - 3*bubble r^2| ≤
        9792/(s*Real.sqrt s) := by
    have h1 := parabolic_row_gain hs hT hTw hb hr
    have hbw := pow_le_pow_left₀ (bubble_nonneg (r/(2*T))) (bubble_le_one _) 2
    exact h1.trans (by simpa only [one_pow, mul_one] using
      mul_le_mul_of_nonneg_left hbw (by positivity : 0 ≤ 9792/(s*Real.sqrt s)))
  have hsqr : Real.sqrt (1+r^2) ≤ 2*R := by
    apply (Real.sqrt_le_iff).2
    refine ⟨by positivity, ?_⟩
    have h := pow_le_pow_left₀ hr.le (hrL.trans hLR) 2
    nlinarith [sq_nonneg (R-1)]
  have hbR : |b| * R^2 ≤ 1 := (mul_le_mul_of_nonneg_left hwin (abs_nonneg b)).trans
    ((le_div_iff₀ hs).1 hb)
  have hc := (core_growth L r hr).trans (mul_le_mul_of_nonneg_left hsqr (by norm_num))
  have hR2 : R ≤ R^2 := by nlinarith [mul_nonneg hRpos.le (sub_nonneg.mpr hR)]
  have him : |b * core L r| ≤ 4 := by
    rw [abs_mul]
    have hg := mul_le_mul_of_nonneg_left hc (abs_nonneg b)
    nlinarith only [hg, mul_le_mul_of_nonneg_left hR2 (abs_nonneg b), hbR]
  have hfield : ‖field L b r‖ ≤ 5 := by
    have h := Complex.norm_le_abs_re_add_abs_im (field L b r)
    change ‖field L b r‖ ≤ |bubble r| + |b * core L r| at h
    rw [abs_of_nonneg (bubble_nonneg _)] at h
    linarith [bubble_le_one r]
  have hcub := (actual_Hartree_complex_Taylor_polynomial_bounds (field L b r) (h r)
    (by norm_num : (0:ℝ) ≤ 5) (norm_nonneg _) hfield le_rfl).2.2.2.1
  have hp := abs_sub_le (radialHartreePotential (fun x => ‖field R b x‖^4) r)
    (3*bubble r^2) (radialHartreePotential (fun x => ‖field L b x‖^4) r)
  rw [abs_sub_comm (3*bubble r^2)] at hp
  have hp2 := hp.trans (add_le_add (hrow R hR hwin) (hrow L hL hLwin))
  rw [full_hessian_localization h hL hLR hr hrL hoff, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  calc
    _ ≤ _ := mul_le_mul hp2 hcub (norm_nonneg _) (by positivity)
    _ = _ := by ring

#print axioms full_hessian_localization
#print axioms full_hessian_localization_gain
end HBL.TypeIIDynamicSelection.MovingCoreHessianLocalization
