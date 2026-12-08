import HBL.V7.DirichletGreenGlobalRadial
import HBL.V7.ExplicitAngularKernel

noncomputable section
open Set Filter MeasureTheory Metric
open scoped ContDiff Topology
namespace HBL.V7.Item19
open HBL.Modulation.Monopole HBL.Modulation.AffineTail HBL.L2Kernel HBL.V7.Spherical

/-- Integration by parts of the radial flux on a ray through the origin.
The test can have an arbitrary nonzero value at zero. -/
theorem interval_flux_test (a φ : ℝ → ℝ) (R : ℝ) (ha : ContDiff ℝ 1 a)
    (hac : AbsolutelyContinuousOnInterval (deriv a) 0 R) (h0 : a 0 = 0)
    (hφ : ContDiff ℝ 1 φ) (hR : φ R = 0) :
    (∫ r in 0..R, (r * deriv a r - a r) * deriv φ r) =
      -(∫ r in 0..R, (r * deriv (deriv a) r) * φ r) := by
  let J := fun r : ℝ => r * deriv a r - a r
  have hId : AbsolutelyContinuousOnInterval (fun r : ℝ => r) 0 R :=
    (show ContDiff ℝ 1 (fun r : ℝ => r) from contDiff_id).contDiffOn.absolutelyContinuousOnInterval
  have hJ : AbsolutelyContinuousOnInterval J 0 R :=
    (hId.fun_mul hac).sub ha.contDiffOn.absolutelyContinuousOnInterval
  have hi := hJ.integral_mul_deriv_eq_deriv_mul hφ.contDiffOn.absolutelyContinuousOnInterval
  have hJ0 : J 0 = 0 := by simp [J,h0]
  rw [hR,hJ0,mul_zero,zero_mul,sub_zero,zero_sub] at hi
  have he : (∫ r in 0..R, deriv J r * φ r) =
      ∫ r in 0..R, (r * deriv (deriv a) r) * φ r := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards [hac.ae_differentiableAt] with r hh hr
    have haD := (ha.differentiable (by norm_num) r).hasDerivAt
    have hd := (((hasDerivAt_id r).mul (hh (uIoc_subset_uIcc hr)).hasDerivAt).sub haD).deriv
    change deriv J r = (1 * deriv a r + r * deriv (deriv a) r) - deriv a r at hd
    rw [hd]
    ring
  exact hi.trans (congrArg Neg.neg he)

/-- A compactly supported Cartesian test is restricted to each ray
with its actual Cartesian directional derivative. No angular symmetry
of the test is assumed. -/
theorem cartesian_ray_flux_test (a : ℝ → ℝ) (R : ℝ) (ha : ContDiff ℝ 1 a)
    (hac : AbsolutelyContinuousOnInterval (deriv a) 0 R) (h0 : a 0 = 0)
    (Φ : PhysicalRadialSpace3 → ℝ) (hΦ : ContDiff ℝ 1 Φ)
    (hR : ∀ w : S2, Φ (R • (w : PhysicalRadialSpace3)) = 0) (w : S2) :
    (∫ r in 0..R, (r * deriv a r - a r) *
      (fderiv ℝ Φ (r • (w : PhysicalRadialSpace3))) (w : PhysicalRadialSpace3)) =
      -(∫ r in 0..R, (r * deriv (deriv a) r) * Φ (r • (w : PhysicalRadialSpace3))) := by
  let γ : ℝ →L[ℝ] PhysicalRadialSpace3 := (1 : ℝ →L[ℝ] ℝ).smulRight (w : PhysicalRadialSpace3)
  have hψ : ContDiff ℝ 1 (fun r : ℝ => Φ (γ r)) := hΦ.comp γ.contDiff
  have hEnd : Φ (γ R) = 0 := by simpa [γ] using hR w
  have h := interval_flux_test a _ R ha hac h0 hψ hEnd
  have hd (r : ℝ) : deriv (fun t : ℝ => Φ (γ t)) r =
      (fderiv ℝ Φ (γ r)) (w : PhysicalRadialSpace3) := by
    have he := ((hΦ.differentiable (by norm_num) (γ r)).hasFDerivAt.comp r γ.hasFDerivAt).hasDerivAt.deriv
    simpa [γ] using he
  simp only [hd] at h
  simpa [γ] using h

#print axioms interval_flux_test
#print axioms cartesian_ray_flux_test
end HBL.V7.Item19
