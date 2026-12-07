import HBL.SelectedClockIntegratedTail
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Function.L2Space

noncomputable section
open MeasureTheory
namespace HBL.DynamicAudit.ChirpMoment

def phase (a r : ℝ) : ℂ := Complex.exp (Complex.I * ((a*r^2 : ℝ) : ℂ))

def weightedDiff (a b : ℝ) (f : ℝ → ℂ) (r : ℝ) : ℂ :=
  (Real.sqrt (1+r^2))⁻¹ • ((phase a r-phase b r)*f r)

private theorem chord (u v : ℝ) :
    ‖Complex.exp (Complex.I*(u:ℂ))-Complex.exp (Complex.I*(v:ℂ))‖ ≤ |u-v| := by
  have he : Complex.exp (Complex.I*(u:ℂ))-Complex.exp (Complex.I*(v:ℂ)) =
      Complex.exp (Complex.I*(v:ℂ)) *
      (Complex.exp (Complex.I*((u-v:ℝ):ℂ))-1) := by
    rw [mul_sub,mul_one,← Complex.exp_add]
    push_cast
    congr 2
    ring
  rw [he,norm_mul,Complex.norm_exp_I_mul_ofReal,one_mul]
  simpa only [Real.norm_eq_abs] using
    (Real.norm_exp_I_mul_ofReal_sub_one_le (x := u-v))

private theorem pointwise_bound (a b r : ℝ) (f : ℝ → ℂ) :
    ‖weightedDiff a b f r‖ ≤ |a-b| *(|r| *‖f r‖) := by
  have hp : 0 < Real.sqrt (1+r^2) := Real.sqrt_pos.2 (by positivity)
  have hs := Real.sq_sqrt (show 0 ≤ 1+r^2 by positivity)
  have hr : |r| ≤ Real.sqrt (1+r^2) := by
    nlinarith [sq_abs r,abs_nonneg r,Real.sqrt_nonneg (1+r^2)]
  have hratio : r^2 / Real.sqrt (1+r^2) ≤ |r| := by
    apply (div_le_iff₀ hp).2
    calc
      r^2 = |r| *|r| := by rw [← pow_two,sq_abs]
      _ ≤ |r| *Real.sqrt (1+r^2) := mul_le_mul_of_nonneg_left hr (abs_nonneg _)
  have hc : ‖phase a r-phase b r‖ ≤ |a-b| *r^2 := by
    unfold phase
    refine (chord _ _).trans_eq ?_
    rw [show a*r^2-b*r^2 = (a-b)*r^2 by ring,abs_mul,abs_of_nonneg (sq_nonneg r)]
  unfold weightedDiff
  rw [norm_smul,norm_mul,Real.norm_of_nonneg (inv_nonneg.mpr hp.le)]
  calc
    _ ≤ (Real.sqrt (1+r^2))⁻¹ * (|a-b| *r^2*‖f r‖) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hc (norm_nonneg _))
        (inv_nonneg.mpr hp.le)
    _ = |a-b| *(r^2 / Real.sqrt (1+r^2))*‖f r‖ := by rw [div_eq_mul_inv]; ring
    _ ≤ |a-b| *|r| *‖f r‖ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hratio (abs_nonneg _))
        (norm_nonneg _)
    _ = _ := by ring

private theorem weightedDiff_measurable (a b : ℝ) {f : ℝ → ℂ}
    {ν : Measure ℝ} (hf : AEStronglyMeasurable f ν) :
    AEStronglyMeasurable (weightedDiff a b f) ν := by
  have hc (c : ℝ) : Continuous (phase c) := by
    unfold phase
    fun_prop
  have hw : Continuous (fun r : ℝ => (Real.sqrt (1+r^2))⁻¹) :=
    (Real.continuous_sqrt.comp (continuous_const.add (continuous_id.pow 2))).inv₀
      (fun r => (Real.sqrt_pos.2 (by positivity : 0 < 1+r^2)).ne')
  exact hw.aestronglyMeasurable.smul (((hc a).sub (hc b)).aestronglyMeasurable.mul hf)

/-- The sourcewise chirp difference is in the negative-Sobolev weighted
spectral L2 space whenever the first frequency moment is in L2. -/
theorem weighted_chirp_difference_memLp (a b : ℝ) (f : ℝ → ℂ) (ν : Measure ℝ)
    (hf : AEStronglyMeasurable f ν)
    (hg : MemLp (fun r => |r| *‖f r‖) 2 ν) :
    MemLp (weightedDiff a b f) 2 ν := by
  refine (hg.const_mul (|a-b|)).mono' (weightedDiff_measurable a b hf) ?_
  exact Filter.Eventually.of_forall (fun r => pointwise_bound a b r f)

/-- Actual integrated spectral estimate (not just a scalar multiplier
estimate). Taking the square root gives the H^{-1} versus gradient
bound for any radial spectral measure, in particular r^2 dr. -/
theorem weighted_chirp_difference_sq (a b : ℝ) (f : ℝ → ℂ) (ν : Measure ℝ)
    (hf : AEStronglyMeasurable f ν)
    (hg : MemLp (fun r => |r| *‖f r‖) 2 ν) :
    (∫ r, ‖weightedDiff a b f r‖^2 ∂ν) ≤
      |a-b|^2 * ∫ r, (|r| *‖f r‖)^2 ∂ν := by
  have hD := weighted_chirp_difference_memLp a b f ν hf hg
  have hi := (memLp_two_iff_integrable_sq_norm
    (weightedDiff_measurable a b hf)).1 hD
  have hu := hg.integrable_sq.const_mul (|a-b|^2)
  calc
    _ ≤ ∫ r, |a-b|^2*(|r| *‖f r‖)^2 ∂ν := by
      apply integral_mono_ae hi hu
      filter_upwards with r
      calc
        ‖weightedDiff a b f r‖^2 ≤ (|a-b| *(|r| *‖f r‖))^2 :=
          pow_le_pow_left₀ (norm_nonneg _) (pointwise_bound a b r f) 2
        _ = _ := by rw [mul_pow]
    _ = _ := integral_const_mul _ _

#print axioms weighted_chirp_difference_memLp
#print axioms weighted_chirp_difference_sq
end HBL.DynamicAudit.ChirpMoment
