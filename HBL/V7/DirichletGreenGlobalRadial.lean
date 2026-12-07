import HBL.V7.DirichletGreenOriginAC
import HBL.PhysicalRadial3LocalPotential
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.Analysis.Calculus.Deriv.Support

noncomputable section
open MeasureTheory Set Filter
open scoped Topology ContDiff
namespace HBL.V7.DirichletGreenGlobalRadial
open HBL.Modulation.Monopole HBL.Modulation.AffineTail
open HBL.V7.DirichletGreenOriginAC

/-- Transfer the archived second derivative argument to the same public
Green representative, removing the explicit ODE input. -/
theorem green_second_derivative_ae (g : ℝ → ℝ)
    (hg : Integrable g halfLineMeasure) :
    ∀ᵐ r ∂halfLineMeasure, deriv (deriv (halfLineMinGreen g)) r = -g r := by
  let f := (Ioi (0 : ℝ)).indicator g
  have hf : Integrable f volume := (integrable_indicator_iff measurableSet_Ioi).2 hg
  have hrep (s : ℝ) (hs : 0 < s) :
      deriv (halfLineMinGreen g) s =
        (∫ t, g t ∂halfLineMeasure) - ∫ t in 0..s, f t := by
    rw [((halfLineMinGreen_C1_of_integrable g hg).1 s).deriv,
      green_slope_interval g hg s hs.le]
    have he : (∫ t in 0..s, g t) = ∫ t in 0..s, f t := by
      rw [intervalIntegral.integral_of_le hs.le, intervalIntegral.integral_of_le hs.le]
      apply setIntegral_congr_fun measurableSet_Ioc
      intro t ht
      exact (indicator_of_mem ht.1 g).symm
    rw [he]
  have hae := ae_mono (Measure.restrict_le_self (s := Ioi (0 : ℝ)))
    (LocallyIntegrable.ae_hasDerivAt_integral hf.locallyIntegrable)
  filter_upwards [hae, ae_restrict_mem (μ := volume) measurableSet_Ioi] with r hr hrpos
  have hr' : 0 < r := hrpos
  have hd := (hasDerivAt_const r (∫ t, g t ∂halfLineMeasure)).sub (hr 0)
  have he : (fun s => (∫ t, g t ∂halfLineMeasure) - ∫ t in 0..s, f t) =ᶠ[𝓝 r]
      deriv (halfLineMinGreen g) := by
    filter_upwards [Ioi_mem_nhds hr'] with s hs using (hrep s hs).symm
  have hder := (hd.congr_of_eventuallyEq he.symm).deriv
  simpa only [zero_sub, show f r = g r from indicator_of_mem hrpos g] using hder

private theorem halfLine_cap (F : ℝ → ℝ) (R : ℝ) (hR : 0 ≤ R)
    (hc : ∀ r : ℝ, R < r → F r = 0) :
    (∫ r, F r ∂halfLineMeasure) = ∫ r in (0 : ℝ)..R, F r := by
  change (∫ r in Ioi (0 : ℝ), F r) = _
  rw [intervalIntegral.integral_of_le hR]
  apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
    (show Ioc (0 : ℝ) R ⊆ Ioi (0 : ℝ) from fun _ hr => hr.1)
  intro r hr
  apply hc
  by_contra hn
  exact hr.2 ⟨hr.1, le_of_not_gt hn⟩

/-- All compact smooth radial tests, including those nonzero at the origin,
for the actual L1 Green forcing. No second derivative assumption remains. -/
theorem green_radial_weak_all_compact (g φ : ℝ → ℝ)
    (hg : Integrable g halfLineMeasure)
    (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) :
    -(∫ r, (halfLineMinGreen g r / r) *
      (r^2 * deriv (deriv φ) r + 2*r*deriv φ r) ∂halfLineMeasure) =
      ∫ r, r*g r*φ r ∂halfLineMeasure := by
  obtain ⟨M,hM⟩ := hc.isCompact.bddAbove
  let R := max 0 (M+1)
  have hR : 0 ≤ R := le_max_left _ _
  have hout (r : ℝ) (hr : R ≤ r) : r ∉ tsupport φ := by
    intro h
    have hm := hM h
    have hb : M+1 ≤ R := le_max_right _ _
    linarith
  have hz (r : ℝ) (hr : R ≤ r) : φ r = 0 :=
    image_eq_zero_of_notMem_tsupport (hout r hr)
  have hd (r : ℝ) (hr : R ≤ r) : deriv φ r = 0 :=
    deriv_of_notMem_tsupport (hout r hr)
  have hdd (r : ℝ) (hr : R < r) : deriv (deriv φ) r = 0 := by
    have he : deriv φ =ᶠ[𝓝 r] (fun _ : ℝ => (0:ℝ)) := by
      filter_upwards [Ioi_mem_nhds hr] with t ht using hd t ht.le
    exact ((hasDerivAt_const r (0:ℝ)).congr_of_eventuallyEq he).deriv
  rw [halfLine_cap _ R hR (by intro r hr; simp only [hdd r hr, hd r hr.le, mul_zero, add_zero]),
      halfLine_cap _ R hR (by intro r hr; simp only [hz r hr.le, mul_zero])]
  exact green_radial_weak_origin g φ hg R hR
    (green_second_derivative_ae g hg) hφ (hz R le_rfl) (hd R le_rfl)

/-- Exact three-dimensional Lebesgue pairing for radial test profiles,
using the actual polar integration formula and the original Green source.
Identification of the spherical average of arbitrary Cartesian tests
with this radial differential expression remains separate. -/
theorem green_threeD_radial_pairing (g φ : ℝ → ℝ)
    (hg : Integrable g halfLineMeasure)
    (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) :
    -(∫ x : PhysicalRadialSpace3, (halfLineMinGreen g ‖x‖ / ‖x‖) *
      (deriv (deriv φ) ‖x‖ + 2/‖x‖ * deriv φ ‖x‖)) =
      ∫ x : PhysicalRadialSpace3, (g ‖x‖ / ‖x‖)*φ ‖x‖ := by
  rw [physicalRadial3_integral (fun r => (halfLineMinGreen g r / r) *
    (deriv (deriv φ) r + 2/r * deriv φ r)),
    physicalRadial3_integral (fun r => (g r / r)*φ r)]
  have hl : (∫ r in Ioi (0:ℝ), r^2 * ((halfLineMinGreen g r / r) *
      (deriv (deriv φ) r + 2/r * deriv φ r))) =
      ∫ r, (halfLineMinGreen g r / r) *
        (r^2 * deriv (deriv φ) r + 2*r*deriv φ r) ∂halfLineMeasure := by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro r hr
    have hp : 0 < r := hr
    field_simp [hp.ne'] <;> ring
  have hright : (∫ r in Ioi (0:ℝ), r^2 * ((g r / r)*φ r)) =
      ∫ r, r*g r*φ r ∂halfLineMeasure := by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro r hr
    have hp : 0 < r := hr
    field_simp [hp.ne'] <;> ring
  rw [hl,hright,← mul_neg,green_radial_weak_all_compact g φ hg hφ hc]

#print axioms green_second_derivative_ae
#print axioms green_radial_weak_all_compact
#print axioms green_threeD_radial_pairing
end HBL.V7.DirichletGreenGlobalRadial
