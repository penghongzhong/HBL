import HBL.V7.Env19MomentTests
import HBL.AffineTailCutoff

/-! An explicit two-moment basis made from the derivatives of the already
verified smooth affine cutoff. The determinant of the moment matrix is -1.
No existence theorem for unspecified test functions is postulated. -/
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ContDiff Interval
namespace HBL.V7.Env19MomentBasis
open HBL.Modulation.AffineTail HBL.V7.Env19MomentTests

def q : ℝ → ℝ := deriv cutoff
def dq : ℝ → ℝ := deriv q

theorem q_smooth : ContDiff ℝ ∞ q :=
  (contDiff_infty_iff_deriv.mp cutoff_contDiff_infty).2

theorem dq_smooth : ContDiff ℝ ∞ dq :=
  (contDiff_infty_iff_deriv.mp q_smooth).2

theorem q_zero_left {r : ℝ} (hr : r < 1) : q r = 0 := by
  have h : HasDerivAt cutoff 0 r := by
    apply (hasDerivAt_const r (0 : ℝ)).congr_of_eventuallyEq
    filter_upwards [gt_mem_nhds hr] with x hx
    exact cutoff_zero_of_le_one x hx.le
  exact h.deriv

theorem q_zero_right {r : ℝ} (hr : 2 < r) : q r = 0 := by
  have h : HasDerivAt cutoff 0 r := by
    apply (hasDerivAt_const r (1 : ℝ)).congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds hr] with x hx
    exact cutoff_one_of_two_le x hx.le
  exact h.deriv

theorem dq_zero_left {r : ℝ} (hr : r < 1) : dq r = 0 := by
  have h : HasDerivAt q 0 r := by
    apply (hasDerivAt_const r (0 : ℝ)).congr_of_eventuallyEq
    filter_upwards [gt_mem_nhds hr] with x hx
    exact q_zero_left hx
  exact h.deriv

theorem dq_zero_right {r : ℝ} (hr : 2 < r) : dq r = 0 := by
  have h : HasDerivAt q 0 r := by
    apply (hasDerivAt_const r (0 : ℝ)).congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds hr] with x hx
    exact q_zero_right hx
  exact h.deriv

theorem moment_basis_integrals (b : ℝ) (hb : 2 < b) :
    primitive q b = 1 ∧ primitive dq b = 0 ∧
      primitive (fun r => r * dq r) b = -1 := by
  have hcut (r : ℝ) : HasDerivAt cutoff (q r) r :=
    ((contDiff_infty_iff_deriv.mp cutoff_contDiff_infty).1 r).hasDerivAt
  have hq (r : ℝ) : HasDerivAt q (dq r) r :=
    ((contDiff_infty_iff_deriv.mp q_smooth).1 r).hasDerivAt
  have hmul (r : ℝ) : HasDerivAt (fun x => x * q x - cutoff x) (r * dq r) r := by
    have h := ((hasDerivAt_id r).mul (hq r)).sub (hcut r)
    convert h using 1
    · funext x
      simp only [Pi.sub_apply, Pi.mul_apply, id_eq]
    · simp only [id_eq, one_mul]
      ring
  have h0 := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun r _ => hcut r) (q_smooth.continuous.intervalIntegrable 0 b)
  have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun r _ => hq r) (dq_smooth.continuous.intervalIntegrable 0 b)
  have h2 := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun r _ => hmul r) ((continuous_id.mul dq_smooth.continuous).intervalIntegrable 0 b)
  change primitive q b = cutoff b - cutoff 0 at h0
  change primitive dq b = q b - q 0 at h1
  change primitive (fun r => r * dq r) b = (b * q b - cutoff b) - (0 * q 0 - cutoff 0) at h2
  rw [cutoff_one_of_two_le b hb.le, cutoff_zero_of_le_one 0 (by norm_num)] at h0 h2
  rw [q_zero_right hb] at h1 h2
  rw [q_zero_left (by norm_num : (0 : ℝ) < 1)] at h1 h2
  constructor
  · linarith
  constructor <;> linarith

def firstMoment (b : ℝ) (f : ℝ → ℝ) : ℝ :=
  primitive (fun r => r * f r) b

/-- Subtract the uniquely prescribed two test-basis components to obtain
a test with zero moments. -/
def balanced (b : ℝ) (f : ℝ → ℝ) : ℝ → ℝ :=
  fun r => f r - primitive f b * q r -
    (primitive f b * firstMoment b q - firstMoment b f) * dq r

theorem balanced_smooth (b : ℝ) (f : ℝ → ℝ) (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (balanced b f) := by
  unfold balanced
  exact (hf.sub (contDiff_const.mul q_smooth)).sub (contDiff_const.mul dq_smooth)

theorem balanced_zero_moments (b : ℝ) (hb : 2 < b)
    (f : ℝ → ℝ) (hf : ContDiff ℝ ∞ f) :
    primitive (balanced b f) b = 0 ∧ firstMoment b (balanced b f) = 0 := by
  obtain ⟨h0, h1, h2⟩ := moment_basis_integrals b hb
  let A := primitive f b
  let B := A * firstMoment b q - firstMoment b f
  have hqi := q_smooth.continuous.intervalIntegrable (μ := volume) (0 : ℝ) b
  have hdqi := dq_smooth.continuous.intervalIntegrable (μ := volume) (0 : ℝ) b
  have hfi := hf.continuous.intervalIntegrable (μ := volume) (0 : ℝ) b
  have hqri := (continuous_id.mul q_smooth.continuous).intervalIntegrable (μ := volume) (0 : ℝ) b
  have hdqri := (continuous_id.mul dq_smooth.continuous).intervalIntegrable (μ := volume) (0 : ℝ) b
  have hfri := (continuous_id.mul hf.continuous).intervalIntegrable (μ := volume) (0 : ℝ) b
  constructor
  · change (∫ r in (0 : ℝ)..b, f r - A * q r - B * dq r) = 0
    rw [intervalIntegral.integral_sub (hfi.sub (hqi.const_mul A)) (hdqi.const_mul B),
      intervalIntegral.integral_sub hfi (hqi.const_mul A), intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul]
    change A - A * primitive q b - B * primitive dq b = 0
    rw [h0, h1]
    ring
  · change (∫ r in (0 : ℝ)..b, r * (f r - A * q r - B * dq r)) = 0
    have he : (∫ r in (0 : ℝ)..b, r * (f r - A * q r - B * dq r)) =
        ∫ r in (0 : ℝ)..b, r * f r - A * (r * q r) - B * (r * dq r) := by
      apply intervalIntegral.integral_congr
      intro r _
      ring
    rw [he, intervalIntegral.integral_sub (hfri.sub (hqri.const_mul A)) (hdqri.const_mul B),
      intervalIntegral.integral_sub hfri (hqri.const_mul A), intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul]
    change firstMoment b f - A * firstMoment b q - B * primitive (fun r => r * dq r) b = 0
    rw [h2]
    dsimp [B]
    ring

theorem balanced_support (a b : ℝ) (ha : a < 1) (hb : 2 < b)
    (f : ℝ → ℝ) (hlo : ∀ x ≤ a, f x = 0) (hhi : ∀ x ≥ b, f x = 0) :
    (∀ x ≤ a, balanced b f x = 0) ∧ (∀ x ≥ b, balanced b f x = 0) := by
  constructor
  · intro r hr
    simp [balanced, hlo r hr, q_zero_left (hr.trans_lt ha), dq_zero_left (hr.trans_lt ha)]
  · intro r hr
    simp [balanced, hhi r hr, q_zero_right (hb.trans_le hr), dq_zero_right (hb.trans_le hr)]

#print axioms q_smooth
#print axioms dq_smooth
#print axioms q_zero_left
#print axioms q_zero_right
#print axioms dq_zero_left
#print axioms dq_zero_right
#print axioms moment_basis_integrals
#print axioms balanced_smooth
#print axioms balanced_zero_moments
#print axioms balanced_support
end HBL.V7.Env19MomentBasis
