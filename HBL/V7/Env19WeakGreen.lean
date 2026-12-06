import HBL.WeightedFreeGreenODE
import Mathlib.Tactic

/-! The actual minimum-kernel Green primitive tested against smooth
functions, with arbitrary measurable (not necessarily continuous) sources.
The test may be nonzero at the endpoint, so the exact boundary contribution
is retained. This is a weak identity, not yet the converse uniqueness
statement for all distributions. -/
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ContDiff
namespace HBL.V7.Env19WeakGreen
open HBL.Modulation.Monopole HBL.Modulation.AffineTail

private theorem test_deriv_zero_far (phi : ℝ → ℝ) (R : ℝ)
    (hfar : ∀ x ≥ R, phi x = 0) {r : ℝ} (hr : R < r) :
    deriv phi r = 0 := by
  have h : HasDerivAt phi 0 r := by
    apply (hasDerivAt_const r (0 : ℝ)).congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds hr] with x hx
    exact hfar x hx.le
  exact h.deriv

private theorem test_second_zero_far (phi : ℝ → ℝ) (R : ℝ)
    (hfar : ∀ x ≥ R, phi x = 0) {r : ℝ} (hr : R < r) :
    deriv (deriv phi) r = 0 := by
  have h : HasDerivAt (deriv phi) 0 r := by
    apply (hasDerivAt_const r (0 : ℝ)).congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds hr] with x hx
    exact test_deriv_zero_far phi R hfar hx
  exact h.deriv

/-- The second derivative of every such test is integrable on the half line. -/
theorem test_second_integrable
    (phi : ℝ → ℝ) (hphi : ContDiff ℝ ∞ phi) (R : ℝ) (hR : 0 ≤ R)
    (hfar : ∀ x ≥ R, phi x = 0) :
    IntegrableOn (fun r => -deriv (deriv phi) r) (Ioi 0) := by
  have hc := ((contDiff_infty_iff_deriv.mp
    ((contDiff_infty_iff_deriv.mp hphi).2)).2).continuous.neg
  have hcompact : IntegrableOn (fun r => -deriv (deriv phi) r) (Ioc (0 : ℝ) R) :=
    (hc.continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
  have htail : IntegrableOn (fun r => -deriv (deriv phi) r) (Ioi R) := by
    have hz : IntegrableOn (fun _ : ℝ => (0 : ℝ)) (Ioi R) := by simp
    refine hz.congr_fun ?_ measurableSet_Ioi
    intro r hr
    change R < r at hr
    simp [test_second_zero_far phi R hfar hr]
  rw [← Ioc_union_Ioi_eq_Ioi hR]
  exact hcompact.union htail

theorem test_second_tail
    (phi : ℝ → ℝ) (hphi : ContDiff ℝ ∞ phi) (R : ℝ) (hR : 0 ≤ R)
    (hfar : ∀ x ≥ R, phi x = 0) {rho : ℝ} (hrho : 0 < rho) :
    (∫ r in Ioi rho, -deriv (deriv phi) r) = deriv phi rho := by
  have hp1 := (contDiff_infty_iff_deriv.mp hphi).2
  have hp2 := (contDiff_infty_iff_deriv.mp hp1).2
  have hint := (test_second_integrable phi hphi R hR hfar).mono_set
    (Ioi_subset_Ioi hrho.le)
  have hfinite (b : ℝ) :
      (∫ r in rho..b, -deriv (deriv phi) r) =
        -deriv phi b - (-deriv phi rho) := by
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun r _ => (((contDiff_infty_iff_deriv.mp hp1).1 r).hasDerivAt).neg)
      (hp2.continuous.neg.intervalIntegrable rho b)
  have hlim := intervalIntegral_tendsto_integral_Ioi rho hint tendsto_id
  have hlim' : Tendsto
      (fun b : ℝ => ∫ r in rho..b, -deriv (deriv phi) r)
      atTop (𝓝 (deriv phi rho)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop R] with b hb
    rw [hfinite b, test_deriv_zero_far phi R hfar hb]
    ring
  exact tendsto_nhds_unique hlim hlim'

theorem test_second_first_moment_interval
    (phi : ℝ → ℝ) (hphi : ContDiff ℝ ∞ phi) (rho : ℝ) :
    (∫ r in (0 : ℝ)..rho, r * (-deriv (deriv phi) r)) =
      -rho * deriv phi rho + phi rho - phi 0 := by
  have hp1 := (contDiff_infty_iff_deriv.mp hphi).2
  have hp2 := (contDiff_infty_iff_deriv.mp hp1).2
  have hb (r : ℝ) : HasDerivAt (fun x => -x * deriv phi x + phi x)
      (r * (-deriv (deriv phi) r)) r := by
    have h1 := ((contDiff_infty_iff_deriv.mp hphi).1 r).hasDerivAt
    have h2 := ((contDiff_infty_iff_deriv.mp hp1).1 r).hasDerivAt
    convert (((hasDerivAt_id r).neg.mul h2).add h1) using 1
    · funext x
      simp only [Pi.add_apply, Pi.mul_apply, Pi.neg_apply, id_eq]
      ring
    · simp only [Pi.neg_apply, id_eq]
      ring
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun r _ => hb r)
    ((continuous_id.mul hp2.continuous.neg).intervalIntegrable 0 rho)
  simpa only [neg_zero, zero_mul, zero_add] using h

/-- The actual half-line minimum kernel tests to phi(rho) - phi(0).
The boundary term is not suppressed by assuming a Dirichlet test. -/
theorem min_green_test_identity
    (phi : ℝ → ℝ) (hphi : ContDiff ℝ ∞ phi) (R : ℝ) (hR : 0 ≤ R)
    (hfar : ∀ x ≥ R, phi x = 0) {rho : ℝ} (hrho : 0 < rho) :
    halfLineMinGreen (fun r => -deriv (deriv phi) r) rho =
      phi rho - phi 0 := by
  have hp2 := (contDiff_infty_iff_deriv.mp
    ((contDiff_infty_iff_deriv.mp hphi).2)).2
  have hcont : Continuous (fun r => -deriv (deriv phi) r) := hp2.continuous.neg
  rw [halfLineMinGreen_split hcont
    (test_second_integrable phi hphi R hR hfar) hrho,
    test_second_first_moment_interval phi hphi rho]
  unfold halfLineGreenTail
  rw [test_second_tail phi hphi R hR hfar hrho]
  ring

/-- Absolute Fubini on the actual product half-line: a first moment of
the source suffices, without any differentiability of that source. -/
theorem green_test_product_integrable
    (g v : ℝ → ℝ) (hg : Measurable g) (hv : Measurable v)
    (hgm : IntegrableOn (fun rho => rho * g rho) (Ioi 0))
    (hvi : IntegrableOn v (Ioi 0)) :
    Integrable (Function.uncurry (fun r rho => v r * min r rho * g rho))
      (halfLineMeasure.prod halfLineMeasure) := by
  have hm : Measurable (Function.uncurry (fun r rho => v r * min r rho * g rho)) := by
    exact ((hv.comp measurable_fst).mul (measurable_fst.min measurable_snd)).mul
      (hg.comp measurable_snd)
  have hmajor := hvi.norm.mul_prod hgm.norm
  refine hmajor.mono' hm.aestronglyMeasurable ?_
  have hpos : ∀ᵐ p : ℝ × ℝ ∂(halfLineMeasure.prod halfLineMeasure),
      p ∈ Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ) := by
    rw [halfLineMeasure, Measure.prod_restrict]
    exact ae_restrict_mem (measurableSet_Ioi.prod measurableSet_Ioi)
  filter_upwards [hpos] with p hp
  change ‖v p.1 * min p.1 p.2 * g p.2‖ ≤ ‖v p.1‖ * ‖p.2 * g p.2‖
  have hr : 0 < p.1 := hp.1
  have hs : 0 < p.2 := hp.2
  rw [norm_mul, norm_mul, norm_mul, Real.norm_eq_abs (min p.1 p.2),
    Real.norm_eq_abs p.2, abs_of_pos (lt_min hr hs), abs_of_pos hs]
  calc
    ‖v p.1‖ * min p.1 p.2 * ‖g p.2‖ ≤
      ‖v p.1‖ * p.2 * ‖g p.2‖ :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (min_le_right _ _) (norm_nonneg _)) (norm_nonneg _)
    _ = ‖v p.1‖ * (p.2 * ‖g p.2‖) := by ring

/-- Exact weak differential equation for the canonical Green primitive,
including the endpoint term. For tests vanishing at zero it is precisely
the usual equation on the open half-line. -/
theorem weak_green_identity
    (g phi : ℝ → ℝ) (hg : Measurable g)
    (hgm : IntegrableOn (fun rho => rho * g rho) (Ioi 0))
    (hphi : ContDiff ℝ ∞ phi) (R : ℝ) (hR : 0 ≤ R)
    (hfar : ∀ x ≥ R, phi x = 0) :
    (∫ r in Ioi (0 : ℝ), halfLineMinGreen g r * (-deriv (deriv phi) r)) =
      ∫ rho in Ioi (0 : ℝ), g rho * (phi rho - phi 0) := by
  let v : ℝ → ℝ := fun r => -deriv (deriv phi) r
  have hp2 := (contDiff_infty_iff_deriv.mp
    ((contDiff_infty_iff_deriv.mp hphi).2)).2
  have hprod := green_test_product_integrable g v hg hp2.continuous.neg.measurable hgm
    (test_second_integrable phi hphi R hR hfar)
  change (∫ r, halfLineMinGreen g r * v r ∂halfLineMeasure) =
    ∫ rho, g rho * (phi rho - phi 0) ∂halfLineMeasure
  calc
    (∫ r, halfLineMinGreen g r * v r ∂halfLineMeasure) =
        ∫ r, ∫ rho, v r * min r rho * g rho ∂halfLineMeasure ∂halfLineMeasure := by
      apply integral_congr_ae
      filter_upwards with r
      unfold halfLineMinGreen
      rw [mul_comm, ← integral_const_mul]
      apply integral_congr_ae
      filter_upwards with rho
      ring
    _ = ∫ rho, ∫ r, v r * min r rho * g rho ∂halfLineMeasure ∂halfLineMeasure :=
      integral_integral_swap hprod
    _ = ∫ rho, g rho * (phi rho - phi 0) ∂halfLineMeasure := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with rho hrho
      rw [← min_green_test_identity phi hphi R hR hfar hrho]
      unfold halfLineMinGreen
      rw [← integral_const_mul]
      apply integral_congr_ae
      filter_upwards with r
      rw [min_comm r rho]
      ring

#print axioms test_second_integrable
#print axioms test_second_tail
#print axioms test_second_first_moment_interval
#print axioms min_green_test_identity
#print axioms green_test_product_integrable
#print axioms weak_green_identity
end HBL.V7.Env19WeakGreen
