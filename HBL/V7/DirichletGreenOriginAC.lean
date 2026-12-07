import HBL.V7.DirichletOriginRadialTest

noncomputable section
open MeasureTheory Set Filter
open scoped Topology ContDiff

namespace HBL.V7.DirichletGreenOriginAC
open HBL.Modulation.Monopole HBL.Modulation.AffineTail
open HBL.V7.DirichletOriginRadialTest

/-- The outgoing Green slope is a primitive of the actual integrable
forcing, including at the Dirichlet endpoint. -/
theorem green_slope_interval (g : ℝ → ℝ)
    (hg : Integrable g halfLineMeasure) (r : ℝ) (hr : 0 ≤ r) :
    halfLineL1GreenSlope g r =
      (∫ x, g x ∂halfLineMeasure) - ∫ x in 0..r, g x := by
  have hgOn : IntegrableOn g (Ioi (0:ℝ)) := hg
  have hIoc : IntegrableOn g (Ioc (0:ℝ) r) :=
    hgOn.mono_set (fun x hx => hx.1)
  have hIoi : IntegrableOn g (Ioi r) := hgOn.mono_set (Ioi_subset_Ioi hr)
  have hdisj : Disjoint (Ioc (0:ℝ) r) (Ioi r) := by
    rw [Set.disjoint_left]
    intro x hx hy
    exact (not_lt_of_ge hx.2) hy
  have hset : Ioc (0:ℝ) r ∪ Ioi r = Ioi 0 := by
    ext x
    simp only [mem_union, mem_Ioc, mem_Ioi]
    constructor
    · rintro (hx | hx)
      · exact hx.1
      · exact hr.trans_lt hx
    · intro hx
      by_cases hxr : x ≤ r
      · exact Or.inl ⟨hx,hxr⟩
      · exact Or.inr (lt_of_not_ge hxr)
  have hsplit := setIntegral_union hdisj measurableSet_Ioi hIoc hIoi
  rw [hset] at hsplit
  unfold halfLineL1GreenSlope
  rw [integral_indicator measurableSet_Ioi]
  change (∫ x, g x ∂((volume.restrict (Ioi (0:ℝ))).restrict (Ioi r))) = _
  rw [Measure.restrict_restrict_of_subset (Ioi_subset_Ioi hr),
    intervalIntegral.integral_of_le hr]
  change (∫ x in Ioi r, g x) = (∫ x in Ioi (0:ℝ), g x) - ∫ x in Ioc (0:ℝ) r, g x
  linarith

/-- Absolute continuity of the derivative of the canonical min-kernel
Green representative all the way to zero, for L1 forcing. -/
theorem green_deriv_AC_origin (g : ℝ → ℝ) (hg : Integrable g halfLineMeasure)
    (R : ℝ) (hR : 0 ≤ R) :
    AbsolutelyContinuousOnInterval (deriv (halfLineMinGreen g)) 0 R := by
  have hgOn : IntegrableOn g (Ioi (0:ℝ)) := hg
  have hi : IntervalIntegrable g volume 0 R :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hR).2
      (hgOn.mono_set (fun x hx => hx.1))
  have hp := hi.absolutelyContinuousOnInterval_intervalIntegral
    (c := (0:ℝ)) (by simp)
  have hc : AbsolutelyContinuousOnInterval
      (fun _ : ℝ => ∫ x, g x ∂halfLineMeasure) 0 R :=
    (show ContDiff ℝ 1 (fun _ : ℝ => ∫ x, g x ∂halfLineMeasure) from contDiff_const).contDiffOn.absolutelyContinuousOnInterval
  have hs : AbsolutelyContinuousOnInterval
      (fun r => (∫ x, g x ∂halfLineMeasure) - ∫ x in 0..r, g x) 0 R :=
    hc.sub hp
  apply hs.congr
  intro r hr
  have hr0 : 0 ≤ r := by
    rw [uIcc_of_le hR] at hr
    exact hr.1
  rw [((halfLineMinGreen_C1_of_integrable g hg).1 r).deriv]
  exact (green_slope_interval g hg r hr0).symm

/-- Actual Green representative in the origin-inclusive radial weak equation.
The almost-everywhere second derivative of this same representative is
still an explicit input; no arbitrary three-dimensional test is asserted. -/
theorem green_radial_weak_origin (g φ : ℝ → ℝ)
    (hg : Integrable g halfLineMeasure) (R : ℝ) (hR : 0 ≤ R)
    (hode : ∀ᵐ r ∂halfLineMeasure,
      deriv (deriv (halfLineMinGreen g)) r = -g r)
    (hφ : ContDiff ℝ ∞ φ) (hφR : φ R = 0) (hφdR : deriv φ R = 0) :
    -(∫ r in 0..R, (halfLineMinGreen g r / r) *
      (r^2 * deriv (deriv φ) r + 2*r*deriv φ r)) =
      ∫ r in 0..R, r*g r*φ r := by
  have hd (r : ℝ) : HasDerivAt (halfLineMinGreen g)
      (deriv (halfLineMinGreen g) r) r :=
    ((halfLineMinGreen_C1_of_integrable g hg).1 r).differentiableAt.hasDerivAt
  exact interval_radial_poisson_test (halfLineMinGreen g) g φ R hR hd
    (green_deriv_AC_origin g hg R hR) hode (halfLineMinGreen_zero g) hφ hφR hφdR

#print axioms green_slope_interval
#print axioms green_deriv_AC_origin
#print axioms green_radial_weak_origin
end HBL.V7.DirichletGreenOriginAC
