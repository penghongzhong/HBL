import HBL.V7.DirichletWeakEquivalence
import HBL.InnerReconstruction.GreenFirstMomentTrace
import Mathlib.Analysis.Calculus.Deriv.Slope

noncomputable section
open MeasureTheory Set Filter
open scoped ContDiff Topology
namespace HBL.V7.DirichletOriginRadialTest
open HBL.Modulation.AffineTail HBL.Modulation.Monopole

/-- The canonical Green quotient has the finite Dirichlet origin value.
Only integrability of the actual source is used. -/
theorem green_radial_origin_limit (g : ℝ → ℝ)
    (hg : Integrable g halfLineMeasure) :
    Tendsto (fun r => halfLineMinGreen g r / r) (𝓝[>] (0:ℝ))
      (𝓝 (halfLineL1GreenSlope g 0)) := by
  have hd := ((halfLineMinGreen_C1_of_integrable g hg).1 0).hasDerivWithinAt
    (s := Ici (0:ℝ))
  have hs := hasDerivWithinAt_iff_tendsto_slope.mp hd
  rw [Ici_sdiff_left] at hs
  apply hs.congr'
  filter_upwards with r
  simp only [slope_def_field, halfLineMinGreen_zero, sub_zero]

/-- No point mass at the origin can arise from the scalar flux of this
canonical Green quotient. This is an endpoint identity, not a claim of
the full three-dimensional weak equation. -/
theorem green_radial_flux_zero (g : ℝ → ℝ)
    (hg : Integrable g halfLineMeasure) :
    Tendsto (fun r => r^2 * deriv (fun t => halfLineMinGreen g t / t) r)
      (𝓝[>] (0:ℝ)) (𝓝 0) := by
  have hc := halfLineMinGreen_C1_of_integrable g hg
  have hq : Continuous (halfLineMinGreen g) :=
    (show Differentiable ℝ (halfLineMinGreen g) from
      fun r => (hc.1 r).differentiableAt).continuous
  have hz : Tendsto (fun r => r * halfLineL1GreenSlope g r - halfLineMinGreen g r)
      (𝓝 (0:ℝ)) (𝓝 0) := by
    have ht : Continuous (fun r : ℝ => r * halfLineL1GreenSlope g r - halfLineMinGreen g r) :=
      (continuous_id.mul hc.2).sub hq
    simpa only [zero_mul,halfLineMinGreen_zero,sub_zero] using
      (ht.continuousAt (x := (0:ℝ))).tendsto
  apply (hz.mono_left nhdsWithin_le_nhds).congr'
  filter_upwards [self_mem_nhdsWithin] with r hr
  have hp : 0 < r := hr
  have he := (hc.1 r |>.div (hasDerivAt_id r) hp.ne').deriv
  change deriv (fun t => halfLineMinGreen g t / t) r = _ at he
  rw [he]
  simp only [id_eq, mul_one]
  field_simp [hp.ne']
  ring

/-- The origin is included in the weak integration by parts identity.
The admissible test need not have vanishing first derivative at zero:
Dirichlet h(0)=0 cancels that boundary term. -/
theorem interval_dirichlet_weak_origin (h g φ : ℝ → ℝ)
    (R : ℝ) (hR : 0 ≤ R)
    (hd : ∀ r, HasDerivAt h (deriv h r) r)
    (hac : AbsolutelyContinuousOnInterval (deriv h) 0 R)
    (hode : ∀ᵐ r ∂halfLineMeasure, deriv (deriv h) r = -g r)
    (hφ : ContDiff ℝ ∞ φ) (h0 : h 0 = 0)
    (hφ0 : φ 0 = 0) (hφR : φ R = 0) (hφdR : deriv φ R = 0) :
    -(∫ r in 0..R, h r * deriv (deriv φ) r) = ∫ r in 0..R, g r * φ r := by
  have hφ1 := (contDiff_infty_iff_deriv.mp hφ).2
  have hφ2 := (contDiff_infty_iff_deriv.mp hφ1).2
  have hφac : AbsolutelyContinuousOnInterval φ 0 R :=
    (hφ.contDiffOn.of_le (by norm_num)).absolutelyContinuousOnInterval
  have hi := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (a := 0) (b := R) (u := h) (u' := deriv h)
    (v := deriv φ) (v' := deriv (deriv φ))
    (fun r _ => hd r) (fun r _ => ((contDiff_infty_iff_deriv.mp hφ1).1 r).hasDerivAt)
    hac.continuousOn.intervalIntegrable (hφ2.continuous.intervalIntegrable 0 R)
  have hj := hac.integral_mul_deriv_eq_deriv_mul hφac
  simp only [h0,hφdR,mul_zero,zero_mul,sub_zero,zero_sub] at hi
  simp only [hφ0,hφR,mul_zero,sub_self,zero_sub] at hj
  have he : ∀ᵐ r ∂(volume : Measure ℝ), r ∈ Ioi (0:ℝ) →
      deriv (deriv h) r = -g r := (ae_restrict_iff' measurableSet_Ioi).mp hode
  have hk : (∫ r in 0..R, deriv (deriv h) r * φ r) =
      -(∫ r in 0..R, g r * φ r) := by
    rw [← intervalIntegral.integral_neg]
    apply intervalIntegral.integral_congr_ae
    filter_upwards [he] with r hr hm
    rw [uIoc_of_le hR] at hm
    rw [hr hm.1,neg_mul]
  linarith

/-- Actual weighted radial Laplacian against an arbitrary smooth radial
test on [0,R], including tests nonzero at the origin. The subsequent
angular averaging of general three-dimensional tests is a separate step. -/
theorem interval_radial_poisson_test (h g φ : ℝ → ℝ)
    (R : ℝ) (hR : 0 ≤ R)
    (hd : ∀ r, HasDerivAt h (deriv h r) r)
    (hac : AbsolutelyContinuousOnInterval (deriv h) 0 R)
    (hode : ∀ᵐ r ∂halfLineMeasure, deriv (deriv h) r = -g r)
    (h0 : h 0 = 0) (hφ : ContDiff ℝ ∞ φ)
    (hφR : φ R = 0) (hφdR : deriv φ R = 0) :
    -(∫ r in 0..R, (h r / r) * (r^2 * deriv (deriv φ) r + 2*r*deriv φ r)) =
      ∫ r in 0..R, r*g r*φ r := by
  let ψ : ℝ → ℝ := fun r => r*φ r
  have hψ : ContDiff ℝ ∞ ψ := contDiff_id.mul hφ
  have hφd := (contDiff_infty_iff_deriv.mp hφ).1
  have hφdd := (contDiff_infty_iff_deriv.mp (contDiff_infty_iff_deriv.mp hφ).2).1
  have hψd : deriv ψ = fun r => φ r + r*deriv φ r := by
    funext r
    have hh := ((hasDerivAt_id r).mul (hφd r).hasDerivAt).deriv
    change deriv (fun t => t * φ t) r = 1 * φ r + r * deriv φ r at hh
    change deriv (fun t => t * φ t) r = _
    simpa only [one_mul] using hh
  have hψdd (r : ℝ) : deriv (deriv ψ) r = 2*deriv φ r + r*deriv (deriv φ) r := by
    rw [hψd]
    have hh := ((hφd r).hasDerivAt.add
      ((hasDerivAt_id r).mul (hφdd r).hasDerivAt)).deriv
    change deriv (fun t => φ t + t * deriv φ t) r =
      deriv φ r + (1 * deriv φ r + r * deriv (deriv φ) r) at hh
    rw [hh]
    ring
  have hWeak := interval_dirichlet_weak_origin h g ψ R hR hd hac hode hψ h0
    (by simp [ψ]) (by simp [ψ,hφR]) (by simp [hψd,hφR,hφdR])
  have hleft : (∫ r in 0..R, (h r / r) *
      (r^2 * deriv (deriv φ) r + 2*r*deriv φ r)) =
      ∫ r in 0..R, h r * deriv (deriv ψ) r := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards with r hr
    rw [uIoc_of_le hR] at hr
    rw [hψdd]
    field_simp [ne_of_gt hr.1]
    ring
  have hright : (∫ r in 0..R, g r * ψ r) = ∫ r in 0..R, r*g r*φ r := by
    apply intervalIntegral.integral_congr
    intro r _
    dsimp [ψ]
    ring
  rw [hleft,← hright]
  exact hWeak

#print axioms green_radial_origin_limit
#print axioms green_radial_flux_zero
#print axioms interval_dirichlet_weak_origin
#print axioms interval_radial_poisson_test
end HBL.V7.DirichletOriginRadialTest
