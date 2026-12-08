import HBL.TypeIIDynamicSelection.ActualHartreeComplexTaylorBubbleBound
import HBL.TypeIIDynamicSelection.ActualHartreeRadialPDECriticalScaling
import HBL.TypeIIDynamicSelection.PhaseFirstCorrectorODE
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic

/-! The actual background-potential row on a growing, cut-off first phase core.
The constants are uniform in both the cutoff radius and the observation radius. -/
noncomputable section
open Set MeasureTheory
namespace HBL.TypeIIDynamicSelection.MovingPhaseCorePotential
open HBL.Modulation HBL.Modulation.Monopole HBL.Modulation.AffineTail

open PhaseFirstCorrectorODE

def core (R r : ℝ) : ℝ := (1 - cutoff (|r|/R)) * firstPhaseCorrector r

theorem core_continuous (R : ℝ) : Continuous (core R) :=
  (continuous_const.sub (cutoff_contDiff_infty.continuous.comp
    (continuous_abs.div_const R))).mul firstPhaseCorrector_continuous

theorem core_compact {R : ℝ} (hR : 0 < R) : HasCompactSupport (core R) := by
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_Icc : IsCompact (Icc (-2*R) (2*R)))
  intro x hx
  by_contra h
  have hfar : 2*R ≤ |x| := by
    by_contra hn
    have ht := abs_lt.mp (lt_of_not_ge hn)
    exact h ⟨by linarith [ht.1],ht.2.le⟩
  exact hx (by simp [core,cutoff_one_of_two_le _ ((le_div_iff₀ hR).2 hfar)])

def field (R b r : ℝ) : ℂ := ⟨bubble r, b * core R r⟩

private theorem bubble_sq (x : ℝ) : bubble x ^ 2 = (1+x^2)⁻¹ := by
  unfold bubble
  rw [inv_pow, Real.sq_sqrt (by positivity)]

/-- A uniform envelope for the appendix's actual phase corrector. -/
theorem core_growth (R x : ℝ) (hx : 0 < x) :
    |core R x| ≤ 2 * Real.sqrt (1 + x^2) := by
  have ha : 0 ≤ Real.arctan x := by simpa using Real.arctan_strictMono.monotone hx.le
  have ht : Real.arctan x ≤ x := by
    simpa using Real.le_tan ha (Real.arctan_lt_pi_div_two x)
  have hl := Real.log_le_sub_one_of_pos (show 0 < 1+x^2 by positivity)
  have hl0 := Real.log_nonneg (show 1 ≤ 1+x^2 by nlinarith [sq_nonneg x])
  have hdiv := (div_le_one hx).2 ht
  have hdiv0 : 0 ≤ Real.arctan x / x := div_nonneg ha hx.le
  have hQ : |x^2 / 4 - x * Real.arctan x + Real.log (1+x^2) + Real.arctan x/x-1|
      ≤ 2*(1+x^2) := abs_le.mpr ⟨by nlinarith [mul_le_mul_of_nonneg_left ht hx.le],
        by nlinarith [mul_nonneg hx.le ha]⟩
  have hs : 0 < Real.sqrt (1+x^2) := Real.sqrt_pos.2 (by positivity)
  have hc : |1-cutoff (x/R)| ≤ 1 := by
    rw [abs_of_nonneg (sub_nonneg.mpr (show cutoff (x/R) ≤ 1 from Real.smoothTransition.le_one _))]
    linarith [show 0 ≤ cutoff (x/R) from Real.smoothTransition.nonneg _]
  unfold core firstPhaseCorrector
  rw [abs_of_pos hx]
  rw [ite_eq_right (ne_of_gt hx), abs_mul, abs_mul]
  calc
    _ ≤ 1 * (|bubble x| * (2*(1+x^2))) := by gcongr
    _ = _ := by
      unfold bubble
      rw [abs_of_pos (inv_pos.mpr hs)]
      field_simp
      nlinarith only [Real.sq_sqrt (show 0 ≤ 1+x^2 by positivity)]

private def excess (R b x : ℝ) : ℝ :=
  2 * b^2 * bubble x ^ 2 * core R x ^ 2 + b^4 * core R x ^ 4

private theorem quartic (R b x : ℝ) :
    ‖field R b x‖ ^ 4 = bubble x ^ 4 + excess R b x := by
  rw [show ‖field R b x‖^4 = (‖field R b x‖^2)^2 by ring]
  simp only [field, Complex.sq_norm, Complex.normSq_apply, excess]
  ring

private theorem bounded_excess {R b : ℝ} (hR : 1 ≤ R) (hb : |b| * R^2 ≤ 1)
    {x : ℝ} (hx : 0 < x) :
    |excess R b x| ≤ 408*b^2 ∧ (2*R ≤ x → excess R b x = 0) := by
  have hR0 : 0 < R := by linarith
  have hoff (h : 2*R ≤ x) : core R x = 0 := by
    simp [core, abs_of_pos hx, cutoff_one_of_two_le (x/R) ((le_div_iff₀ hR0).2 h)]
  have hz (h : 2*R ≤ x) : excess R b x = 0 := by simp [excess, hoff h]
  refine ⟨?_, hz⟩
  by_cases h : 2*R ≤ x
  · rw [hz h, abs_zero]; positivity
  have hc2 : core R x ^ 2 ≤ 4*(1+x^2) := by
    have ht := pow_le_pow_left₀ (abs_nonneg _) (core_growth R x hx) 2
    rw [sq_abs, mul_pow, Real.sq_sqrt (by positivity)] at ht
    linarith
  have hw : bubble x^2 * core R x^2 ≤ 4 := by
    rw [bubble_sq, inv_mul_eq_div]
    exact (div_le_iff₀ (by positivity)).2 (by linarith)
  have hx2 : x^2 ≤ (2*R)^2 := pow_le_pow_left₀ hx.le (le_of_not_ge h) 2
  have hR2 : 1 ≤ R^2 := by nlinarith [sq_nonneg (R-1)]
  have hcR : core R x^2 ≤ 20*R^2 := by nlinarith only [hc2,hx2,hR2]
  have hxB : |b| * core R x^2 ≤ 20 :=
    (mul_le_mul_of_nonneg_left hcR (abs_nonneg b)).trans (by nlinarith only [hb])
  have hxB2 := pow_le_pow_left₀ (mul_nonneg (abs_nonneg b) (sq_nonneg _)) hxB 2
  rw [mul_pow, sq_abs] at hxB2
  unfold excess
  rw [abs_of_nonneg (by positivity)]
  nlinarith only [mul_le_mul_of_nonneg_left hw (sq_nonneg b),
    mul_le_mul_of_nonneg_left hxB2 (sq_nonneg b)]

private theorem compact_envelope (F : ℝ → ℝ) {L M : ℝ} (hL : 0 < L) (hM : 0 ≤ M)
    (hf : ∀ x, 0 < x → |F x| ≤ M ∧ (L ≤ x → F x = 0)) {x : ℝ} (hx : 0 < x) :
    |F x| ≤ (M*(1+L^2)^2) * bubble x ^ 4 := by
  rw [show bubble x ^ 4 = (bubble x ^ 2)^2 by ring, bubble_sq, inv_pow, ← div_eq_mul_inv]
  apply (le_div_iff₀ (by positivity)).2
  by_cases h : L ≤ x
  · rw [(hf x hx).2 h, abs_zero, zero_mul]; positivity
  have hxL := pow_le_pow_left₀ hx.le (le_of_not_ge h) 2
  exact mul_le_mul (hf x hx).1 (pow_le_pow_left₀ (by positivity) (by linarith) 2)
    (by positivity) hM

private theorem potential_const (a : ℝ) (F : ℝ → ℝ) (r : ℝ) :
    radialHartreePotential (fun x => a*F x) r = a*radialHartreePotential F r := by
  unfold radialHartreePotential
  simp_rw [show ∀ x : ℝ, x * hartreeRadialLog r x * (a * F x) =
      a * (x * hartreeRadialLog r x * F x) from fun x => by ring]
  rw [integral_const_mul]
  ring

/-- Dilating a bounded density in a ball costs precisely one power of its radius.
It also retains a scaled W² output envelope. -/
theorem ball_potential_bound (F : ℝ → ℝ) (hm : Measurable F) {L M r : ℝ}
    (hL : 0 < L) (hM : 0 ≤ M) (hr : 0 < r)
    (hf : ∀ x, 0 < x → |F x| ≤ M ∧ (L ≤ x → F x = 0)) :
    IntegrableOn (fun x => x * hartreeRadialLog r x * F x) (Ioi 0) ∧
      |radialHartreePotential F r| ≤ 12 * L * M * bubble (r/L)^2 := by
  have hInt := (actual_Hartree_bubble_four_potential_domination F hm
    (mul_nonneg hM (sq_nonneg _)) (fun x hx => compact_envelope F hL hM hf hx) hr).1
  let G := fun x => F (L*x)
  have hg : ∀ x, 0 < x → |G x| ≤ M ∧ ((1:ℝ) ≤ x → G x = 0) := by
    intro x hx
    exact ⟨(hf _ (mul_pos hL hx)).1, fun h => (hf _ (mul_pos hL hx)).2
      (by nlinarith [mul_le_mul_of_nonneg_left h hL.le])⟩
  have herr := (actual_Hartree_bubble_four_potential_domination G
    (hm.comp (measurable_const.mul measurable_id)) (mul_nonneg hM (sq_nonneg _))
    (fun x hx => compact_envelope G zero_lt_one hM hg hx) (div_pos hr hL)).2
  have hscale := actual_Hartree_radial_potential_scale_quartic_density L (r/L) hL F
  change radialHartreePotential (fun x => L^2*G x) (r/L) =
    L * radialHartreePotential F (L*(r/L)) at hscale
  rw [potential_const, show L*(r/L) = r by field_simp] at hscale
  have heq : radialHartreePotential F r = L * radialHartreePotential G (r/L) := by
    apply mul_left_cancel₀ hL.ne'
    nlinarith only [hscale]
  refine ⟨hInt, ?_⟩
  rw [heq,abs_mul,abs_of_pos hL]
  nlinarith only [mul_le_mul_of_nonneg_left herr hL.le]

/-- Absolutely convergent full background row and uniform difference from P(W⁴).
The excess uses the actual growing cutoff and the appendix phase function. -/
theorem moving_core_quartic_row {R b r : ℝ} (hR : 1 ≤ R)
    (hb : |b| *R^2 ≤ 1) (hr : 0 < r) :
    IntegrableOn (fun x => x * hartreeRadialLog r x * ‖field R b x‖^4) (Ioi 0) ∧
      |radialHartreePotential (fun x => ‖field R b x‖^4) r - 3*bubble r^2| ≤
        9792 * (R*b^2) * bubble (r/(2*R))^2 := by
  have hE : Measurable (excess R b) := by
    have hcore := (core_continuous R).measurable
    unfold excess
    have hW := bubble_contDiff_infty.continuous.measurable
    fun_prop
  have h := ball_potential_bound (excess R b) hE (by linarith : 0 < 2*R)
    (by positivity : 0 ≤ 408*b^2) hr (fun _ hx => bounded_excess hR hb hx)
  have hi := radialHartreeBubble_four_integrable hr
  have hid (x : ℝ) : x * hartreeRadialLog r x * ‖field R b x‖^4 =
      x * hartreeRadialLog r x * bubble x^4 + x * hartreeRadialLog r x * excess R b x := by
    rw [quartic, mul_add]
  refine ⟨(hi.add h.1).congr (Filter.Eventually.of_forall fun x => (hid x).symm), ?_⟩
  have hs : radialHartreePotential (fun x => ‖field R b x‖^4) r =
      radialHartreePotential (fun x => bubble x^4) r + radialHartreePotential (excess R b) r := by
    unfold radialHartreePotential
    simp_rw [hid]
    rw [integral_add hi h.1, mul_add]
  rw [hs,radialHartreePotential_bubble_four hr,add_sub_cancel_left]
  linarith only [h.2]

/-- In the parabolic window the uniform time weight is s^(-3/2). -/
theorem parabolic_row_gain {s R b r : ℝ} (hs : 0 < s) (hR : 1 ≤ R)
    (hwin : R^2 ≤ s) (hb : |b| ≤ 1/s) (hr : 0 < r) :
    |radialHartreePotential (fun x => ‖field R b x‖^4) r - 3*bubble r^2| ≤
      (9792 / (s*Real.sqrt s)) * bubble (r/(2*R))^2 := by
  have hsqrt := Real.sqrt_pos.mpr hs
  have hsq := Real.sq_sqrt hs.le
  have hRb : |b| *R^2 ≤ 1 := (mul_le_mul_of_nonneg_left hwin (abs_nonneg b)).trans
    ((le_div_iff₀ hs).mp hb)
  have hRu : R ≤ Real.sqrt s := by nlinarith only [hwin,hsq,hsqrt,hR]
  have hb2 := pow_le_pow_left₀ (abs_nonneg _) hb 2
  rw [sq_abs] at hb2
  have hgain : R*b^2 ≤ 1/(s*Real.sqrt s) := by
    calc
      _ ≤ Real.sqrt s*(1/s)^2 := mul_le_mul hRu hb2 (sq_nonneg _) hsqrt.le
      _ = _ := by field_simp; nlinarith only [hsq]
  exact (moving_core_quartic_row hR hRb hr).2.trans
    (mul_le_mul_of_nonneg_right (by simpa only [div_eq_mul_inv, one_mul] using mul_le_mul_of_nonneg_left hgain (by norm_num : (0:ℝ) ≤ 9792)) (sq_nonneg _))

#print axioms core_continuous
#print axioms core_compact
#print axioms core_growth
#print axioms ball_potential_bound
#print axioms moving_core_quartic_row
#print axioms parabolic_row_gain
end HBL.TypeIIDynamicSelection.MovingPhaseCorePotential
