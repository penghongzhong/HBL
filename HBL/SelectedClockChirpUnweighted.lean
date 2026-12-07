import HBL.SelectedClockChirpMoment

noncomputable section
open MeasureTheory
namespace HBL.DynamicAudit.ChirpUnweighted
open HBL.DynamicAudit.ChirpMoment

private theorem exp_chord (u v : ℝ) :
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

/-- The unweighted moving chirp is one-half Hölder in squared spectral
L2 with only one source moment; no negative Sobolev weight is used. -/
theorem chirp_unweighted_sq_pointwise (a b r : ℝ) (f : ℝ → ℂ) :
    ‖(phase a r-phase b r)*f r‖^2 ≤
      2*|a-b| *(|r| *‖f r‖)^2 := by
  have hc : ‖phase a r-phase b r‖ ≤ |a-b| *r^2 := by
    unfold phase
    refine (exp_chord _ _).trans_eq ?_
    rw [show a*r^2-b*r^2 = (a-b)*r^2 by ring,abs_mul,abs_of_nonneg (sq_nonneg r)]
  have hna : ‖phase a r‖ = 1 := Complex.norm_exp_I_mul_ofReal _
  have hnb : ‖phase b r‖ = 1 := Complex.norm_exp_I_mul_ofReal _
  have h2 : ‖phase a r-phase b r‖ ≤ 2 := by
    have h := norm_sub_le (phase a r) (phase b r)
    rw [hna,hnb] at h
    exact h.trans_eq (by norm_num)
  have hsq : ‖phase a r-phase b r‖^2 ≤ 2*(|a-b| *r^2) := by
    rw [pow_two]
    exact mul_le_mul h2 hc (norm_nonneg _) (by norm_num)
  rw [norm_mul,mul_pow,mul_pow,sq_abs]
  calc
    _ ≤ (2*(|a-b| *r^2))*‖f r‖^2 :=
      mul_le_mul_of_nonneg_right hsq (sq_nonneg _)
    _ = _ := by ring

private theorem chirp_measurable (a b : ℝ) {f : ℝ → ℂ}
    {ν : Measure ℝ} (hf : AEStronglyMeasurable f ν) :
    AEStronglyMeasurable (fun r => (phase a r-phase b r)*f r) ν := by
  have hc (c : ℝ) : Continuous (phase c) := by
    unfold phase
    fun_prop
  exact ((hc a).sub (hc b)).aestronglyMeasurable.mul hf

theorem chirp_unweighted_memLp (a b : ℝ) (f : ℝ → ℂ) (ν : Measure ℝ)
    (hf : AEStronglyMeasurable f ν)
    (hg : MemLp (fun r => |r| *‖f r‖) 2 ν) :
    MemLp (fun r => (phase a r-phase b r)*f r) 2 ν := by
  apply (hg.const_mul (Real.sqrt (2*|a-b|))).mono' (chirp_measurable a b hf)
  filter_upwards with r
  have h := chirp_unweighted_sq_pointwise a b r f
  have hp : 0 ≤ 2*|a-b| := by positivity
  have hs := Real.sq_sqrt hp
  have hR : 0 ≤ Real.sqrt (2*|a-b|)*(|r| *‖f r‖) := by positivity
  have hR2 : (Real.sqrt (2*|a-b|)*(|r| *‖f r‖))^2 =
      2*|a-b| *(|r| *‖f r‖)^2 := by rw [mul_pow,hs]
  rw [← hR2] at h
  exact (sq_le_sq₀ (norm_nonneg _) hR).1 h

theorem chirp_unweighted_sq (a b : ℝ) (f : ℝ → ℂ) (ν : Measure ℝ)
    (hf : AEStronglyMeasurable f ν)
    (hg : MemLp (fun r => |r| *‖f r‖) 2 ν) :
    (∫ r, ‖(phase a r-phase b r)*f r‖^2 ∂ν) ≤
      (2*|a-b|)*∫ r, (|r| *‖f r‖)^2 ∂ν := by
  have hm := chirp_unweighted_memLp a b f ν hf hg
  have hi := (memLp_two_iff_integrable_sq_norm (chirp_measurable a b hf)).1 hm
  have hu := hg.integrable_sq.const_mul (2*|a-b|)
  calc
    _ ≤ ∫ r, (2*|a-b|)*(|r| *‖f r‖)^2 ∂ν := by
      apply integral_mono_ae hi hu
      exact Filter.Eventually.of_forall (fun r => chirp_unweighted_sq_pointwise a b r f)
    _ = _ := integral_const_mul _ _

#print axioms chirp_unweighted_sq_pointwise
#print axioms chirp_unweighted_memLp
#print axioms chirp_unweighted_sq
end HBL.DynamicAudit.ChirpUnweighted
