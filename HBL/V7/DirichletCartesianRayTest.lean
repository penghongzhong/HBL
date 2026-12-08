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
    simpa [γ, Function.comp_def] using he
  simp only [hd] at h
  simpa [γ] using h

#print axioms interval_flux_test
#print axioms cartesian_ray_flux_test
private abbrev X := PhysicalRadialSpace3
private abbrev mu : Measure X := volume
private abbrev P := S2 × Ioi (0 : ℝ)

theorem polar_cartesian_integral (F : X → ℝ) (hF : Integrable F mu) :
    (∫ x, F x ∂mu) =
      ∫ w : S2, (∫ r in Ioi (0 : ℝ), r ^ 2 * F (r • (w : X))) ∂surface := by
  let H := homeomorphUnitSphereProd X
  have hd : Module.finrank ℝ X - 1 = 2 := by simp [X, PhysicalRadialSpace3]
  have hp : MeasurePreserving H (mu.comap Subtype.val)
      (surface.prod (Measure.volumeIoiPow 2)) := by
    simpa only [H, surface, hd] using mu.measurePreserving_homeomorphUnitSphereProd
  let G : P → ℝ := fun p => F ((p.2 : ℝ) • (p.1 : X))
  have hc : (fun x : ({0}ᶜ : Set X) => G (H x)) = (fun x : ({0}ᶜ : Set X) => F (x : X)) := by
    funext x
    change F (((H x).2 : ℝ) • ((H x).1 : X)) = F (x : X)
    apply congrArg F
    calc
      _ = ((H.symm (H x) : ({0}ᶜ : Set X)) : X) := by rfl
      _ = (x : X) := congrArg Subtype.val (H.symm_apply_apply x)
  have hi : Integrable G (surface.prod (Measure.volumeIoiPow 2)) := by
    apply (hp.integrable_comp_emb H.measurableEmbedding).mp
    change Integrable (fun x => G (H x)) _
    rw [hc]
    exact (integrableOn_iff_comap_subtypeVal (measurableSet_singleton _).compl).mp
      hF.integrableOn
  calc
    _ = ∫ x : ({0}ᶜ : Set X), F (x : X) ∂mu.comap Subtype.val := by
      rw [integral_subtype_comap (measurableSet_singleton _).compl F,
        restrict_compl_singleton]
    _ = ∫ p, G p ∂surface.prod (Measure.volumeIoiPow 2) := by
      rw [← hp.integral_comp H.measurableEmbedding G, hc]
    _ = ∫ w : S2, (∫ t : Ioi (0 : ℝ), G (w,t) ∂Measure.volumeIoiPow 2) ∂surface :=
      integral_prod G hi
    _ = _ := by
      apply integral_congr_ae
      filter_upwards with w
      simp only [Measure.volumeIoiPow, ENNReal.ofReal]
      rw [integral_withDensity_eq_integral_smul,
        integral_subtype_comap measurableSet_Ioi (fun r => Real.toNNReal (r ^ 2) • F (r • (w : X)))]
      · apply setIntegral_congr_fun measurableSet_Ioi
        intro r hr
        dsimp only
        rw [NNReal.smul_def, Real.coe_toNNReal _ (sq_nonneg r), smul_eq_mul]
      · exact (measurable_subtype_coe.pow_const _).real_toNNReal

private theorem ball_polar_integral (F : X → ℝ) (R : ℝ) (hR : 0 ≤ R)
    (hF : IntegrableOn F (ball 0 R) mu) :
    (∫ x in ball (0 : X) R, F x) =
      ∫ w : S2, (∫ r in 0..R, r^2 * F (r • (w : X))) ∂surface := by
  let G := (ball (0 : X) R).indicator F
  have hG : Integrable G mu := (integrable_indicator_iff measurableSet_ball).2 hF
  rw [← integral_indicator measurableSet_ball]
  change (∫ x, G x) = _
  rw [polar_cartesian_integral G hG]
  apply integral_congr_ae
  filter_upwards with w
  have hmem (r : ℝ) (hr : 0 < r) : (r • (w : X) ∈ ball (0 : X) R) ↔ r < R := by
    simp only [mem_ball, dist_zero_right, norm_smul, norm_sphere_point, Real.norm_eq_abs,
      abs_of_pos hr, mul_one]
  rw [intervalIntegral.integral_of_le hR, integral_Ioc_eq_integral_Ioo]
  calc
    _ = ∫ r in Ioo 0 R, r^2 * G (r • (w : X)) := by
      apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
        (fun r (hr : r ∈ Ioo (0:ℝ) R) => hr.1)
      intro r hr
      have hn : r • (w : X) ∉ ball (0 : X) R := fun h => hr.2 ⟨hr.1,(hmem r hr.1).mp h⟩
      simp only [G, indicator_of_notMem hn, mul_zero]
    _ = _ := by
      apply setIntegral_congr_fun measurableSet_Ioo
      intro r hr
      change r^2 * G (r • (w : X)) = r^2 * F (r • (w : X))
      rw [show G (r • (w : X)) = F (r • (w : X)) from indicator_of_mem ((hmem r hr.1).2 hr.2) _]

private theorem norm_factor_integrable (f : ℝ → ℝ) (R : ℝ)
    (hf : IntegrableOn (fun r => r^2 * f r) (Ioo 0 R)) :
    IntegrableOn (fun x : X => f ‖x‖) (ball 0 R) mu := by
  apply (integrableOn_fun_norm_addHaar mu).2
  have hdim : Module.finrank ℝ X = 3 := by simp [X, PhysicalRadialSpace3]
  simpa only [hdim, Nat.reduceSub, smul_eq_mul] using hf

/-- The variational identity on actual three-dimensional Lebesgue measure,
for every Cartesian test vanishing on the outer sphere. The test may take
any value at the origin and need not be radial. -/
theorem physical_ball_dirichlet_flux (a : ℝ → ℝ) (R : ℝ) (hR : 0 < R)
    (ha : ContDiff ℝ 1 a) (hac : AbsolutelyContinuousOnInterval (deriv a) 0 R)
    (h0 : a 0 = 0) (Φ : X → ℝ) (hΦ : ContDiff ℝ 1 Φ)
    (hEnd : ∀ w : S2, Φ (R • (w : X)) = 0) :
    (∫ x in ball (0 : X) R, ((‖x‖ * deriv a ‖x‖ - a ‖x‖) / ‖x‖^2) *
      (fderiv ℝ Φ x (‖x‖⁻¹ • x))) =
      -(∫ x in ball (0 : X) R, (deriv (deriv a) ‖x‖ / ‖x‖) * Φ x) := by
  let v := fun r : ℝ => (r * deriv a r-a r)/r^2
  let g := fun r : ℝ => deriv (deriv a) r/r
  let T := fun x : X => fderiv ℝ Φ x (‖x‖⁻¹ • x)
  have hD := hΦ.continuous_fderiv (by norm_num)
  obtain ⟨B,hB⟩ := (isCompact_closedBall (0 : X) R).exists_bound_of_continuousOn hD.continuousOn
  obtain ⟨C,hC⟩ := (isCompact_closedBall (0 : X) R).exists_bound_of_continuousOn hΦ.continuous.continuousOn
  have hT : Measurable T := by
    unfold T
    have hm := hD.measurable
    fun_prop
  have hBnd : ∀ᵐ x ∂mu.restrict (ball (0 : X) R), ‖T x‖ ≤ B := by
    filter_upwards [ae_restrict_mem (μ := mu) measurableSet_ball] with x hx
    have hU : ‖‖x‖⁻¹ • x‖ ≤ 1 := by
      by_cases hz : x = 0
      · simp [hz]
      · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg x)),
          inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz)]
    exact ((fderiv ℝ Φ x).le_opNorm _).trans
      ((mul_le_mul_of_nonneg_left hU (norm_nonneg _)).trans
        (by simpa only [mul_one] using hB x (ball_subset_closedBall hx)))
  have hCnd : ∀ᵐ x ∂mu.restrict (ball (0 : X) R), ‖Φ x‖ ≤ C := by
    filter_upwards [ae_restrict_mem (μ := mu) measurableSet_ball] with x hx
    exact hC x (ball_subset_closedBall hx)
  have hv : IntegrableOn (fun x : X => v ‖x‖) (ball 0 R) mu := by
    apply norm_factor_integrable
    have hJ : IntegrableOn (fun r : ℝ => r * deriv a r - a r) (Icc 0 R) volume :=
      ((continuous_id.mul ha.continuous_deriv_one).sub ha.continuous).integrableOn_Icc
    apply (hJ.mono_set Ioo_subset_Icc_self).congr
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo] with r hr
    change r * deriv a r - a r = r^2 * ((r*deriv a r-a r)/r^2)
    field_simp [ne_of_gt hr.1]
  have hg : IntegrableOn (fun x : X => g ‖x‖) (ball 0 R) mu := by
    apply norm_factor_integrable
    have hi : IntervalIntegrable (fun r : ℝ => r*deriv (deriv a) r) volume 0 R :=
      hac.intervalIntegrable_deriv.continuousOn_mul continuous_id.continuousOn
    apply (((intervalIntegrable_iff_integrableOn_Ioc_of_le hR.le).mp hi).mono_set Ioo_subset_Ioc_self).congr
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo] with r hr
    change r * deriv (deriv a) r = r^2 * (deriv (deriv a) r / r)
    field_simp [ne_of_gt hr.1]
    <;> ring
  have hL : IntegrableOn (fun x : X => v ‖x‖ * T x) (ball 0 R) mu := by
    exact hv.mul_bdd hT.aestronglyMeasurable hBnd
  have hG : IntegrableOn (fun x : X => g ‖x‖ * Φ x) (ball 0 R) mu := by
    exact hg.mul_bdd hΦ.continuous.aestronglyMeasurable hCnd
  change (∫ x in ball (0 : X) R, v ‖x‖ * T x) = -(∫ x in ball (0 : X) R, g ‖x‖ * Φ x)
  rw [ball_polar_integral _ R hR.le hL, ball_polar_integral _ R hR.le hG, ← integral_neg]
  apply integral_congr_ae
  filter_upwards with w
  have hw (r : ℝ) (hr : 0 < r) : ‖r • (w : X)‖ = r := by
    rw [norm_smul, norm_sphere_point, Real.norm_eq_abs, abs_of_pos hr, mul_one]
  have hleft : (∫ r in 0..R, r^2*(v ‖r • (w : X)‖ * T (r • (w : X)))) =
      ∫ r in 0..R, (r*deriv a r-a r) * fderiv ℝ Φ (r • (w : X)) (w : X) := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards with r hr
    rw [uIoc_of_le hR.le] at hr
    simp only [T, hw r hr.1, smul_smul, inv_mul_cancel₀ (ne_of_gt hr.1), one_smul, v]
    field_simp [ne_of_gt hr.1]
  have hright : (∫ r in 0..R, r^2*(g ‖r • (w : X)‖ * Φ (r • (w : X)))) =
      ∫ r in 0..R, (r*deriv (deriv a) r) * Φ (r • (w : X)) := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards with r hr
    rw [uIoc_of_le hR.le] at hr
    simp only [hw r hr.1, g]
    field_simp [ne_of_gt hr.1]
    <;> ring
  rw [hleft,hright]
  exact cartesian_ray_flux_test a R ha hac h0 Φ hΦ hEnd w

#print axioms physical_ball_dirichlet_flux

end HBL.V7.Item19
