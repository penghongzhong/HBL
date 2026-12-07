import HBL.SelectedClockChirpMoment
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

noncomputable section
open MeasureTheory Set
namespace HBL.DynamicAudit.DilationMoment

/-- The source-dependent dilation in the exact moving Fourier row. -/
def dilate (f : ℝ → ℂ) (d r : ℝ) : ℂ :=
  f (Real.exp (-d)*r)

theorem dilate_hasDerivAt (f : ℝ → ℂ) (hf : Differentiable ℝ f) (d r : ℝ) :
    HasDerivAt (fun u => dilate f u r)
      ((-Real.exp (-d)*r) • deriv f (Real.exp (-d)*r)) d := by
  have hi : HasDerivAt (fun u : ℝ => Real.exp (-u)*r)
      (-Real.exp (-d)*r) d := by
    simpa [Function.comp_def] using
      (((Real.hasDerivAt_exp (-d)).comp d (hasDerivAt_id d).neg).mul_const r)
  exact (hf _).hasDerivAt.scomp d hi

/-- An actual dilation difference, without any operator norm continuity
hypothesis on the whole spectral L2 space. -/
theorem dilate_difference_pointwise (f : ℝ → ℂ) (hf : Differentiable ℝ f)
    (a b r G : ℝ) (hab : a ≤ b)
    (hG : ∀ d ∈ Icc a b,
      |Real.exp (-d)*r| * ‖deriv f (Real.exp (-d)*r)‖ ≤ G) :
    ‖dilate f b r-dilate f a r‖ ≤ (b-a)*G := by
  have hd (d : ℝ) (_ : d ∈ Icc a b) :
      HasDerivWithinAt (fun u => dilate f u r)
        ((-Real.exp (-d)*r) • deriv f (Real.exp (-d)*r)) (Icc a b) d :=
    (dilate_hasDerivAt f hf d r).hasDerivWithinAt
  have hg (d : ℝ) (hd' : d ∈ Ico a b) :
      ‖(-Real.exp (-d)*r) • deriv f (Real.exp (-d)*r)‖ ≤ G := by
    rw [norm_smul,Real.norm_eq_abs,neg_mul,abs_neg]
    exact hG d ⟨hd'.1,hd'.2.le⟩
  have hh := norm_image_sub_le_of_norm_deriv_le_segment' hd hg b
    (right_mem_Icc.2 hab)
  simpa only [mul_comm G (b-a)] using hh

/-- An integrated spectral dilation estimate with a source derivative
envelope. The same measure can be chosen as the radial Fourier weight. -/
theorem dilate_difference_sq (f : ℝ → ℂ) (hf : Differentiable ℝ f)
    (a b : ℝ) (hab : a ≤ b) (G : ℝ → ℝ) (nu : Measure ℝ)
    (hG : MemLp G 2 nu) (hG0 : ∀ r, 0 ≤ G r)
    (hbound : ∀ r d, d ∈ Icc a b →
      |Real.exp (-d)*r| * ‖deriv f (Real.exp (-d)*r)‖ ≤ G r) :
    (∫ r, ‖dilate f b r-dilate f a r‖^2 ∂nu) ≤
      (b-a)^2 * ∫ r, (G r)^2 ∂nu := by
  have hc (d : ℝ) : Continuous (dilate f d) :=
    hf.continuous.comp (continuous_const.mul continuous_id)
  have hm := ((hc b).sub (hc a)).aestronglyMeasurable (μ := nu)
  have hp (r : ℝ) : ‖dilate f b r-dilate f a r‖ ≤ (b-a)*G r :=
    dilate_difference_pointwise f hf a b r (G r) hab (hbound r)
  have hmem : MemLp (fun r => dilate f b r-dilate f a r) 2 nu := by
    refine (hG.const_mul (b-a)).mono' hm ?_
    exact Filter.Eventually.of_forall hp
  have hi := (memLp_two_iff_integrable_sq_norm hm).1 hmem
  have hu := hG.integrable_sq.const_mul ((b-a)^2)
  calc
    _ ≤ ∫ r, (b-a)^2*(G r)^2 ∂nu := by
      apply integral_mono_ae hi hu
      filter_upwards with r
      calc
        ‖dilate f b r-dilate f a r‖^2 ≤ ((b-a)*G r)^2 :=
          pow_le_pow_left₀ (norm_nonneg _) (hp r) 2
        _ = _ := by rw [mul_pow]
    _ = _ := integral_const_mul _ _

#print axioms dilate_hasDerivAt
#print axioms dilate_difference_pointwise
#print axioms dilate_difference_sq
end HBL.DynamicAudit.DilationMoment
