import HBL.V7.DotItem19.Item19TwoChannelPhysicalEquations
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

noncomputable section
open Filter Set MeasureTheory
open scoped Topology
namespace HBL.V7.Item19
open HBL.Modulation.AffineTail

/-- The Dirichlet and zero-slope conditions remove both affine modes.
No pointwise second derivative or imposed boundary value at infinity is used. -/
theorem reverse_physicalGreen
    (h g : ℝ → ℝ) (hg : Integrable g halfLineMeasure)
    (hd : DifferentiableOn ℝ h (Ioi 0))
    (hcont : ContinuousWithinAt h (Ioi 0) 0) (h0 : h 0 = 0)
    (hac : ∀ a b : ℝ, 0 < a → a ≤ b → AbsolutelyContinuousOnInterval (deriv h) a b)
    (hode : ∀ᵐ r ∂halfLineMeasure, deriv (deriv h) r = -g r)
    (hslope : Tendsto (deriv h) atTop (𝓝 0)) :
    EqOn h (physicalGreen g) (Ici 0) := by
  have hode' : ∀ᵐ r ∂(volume : Measure ℝ), r ∈ Ioi (0:ℝ) →
      deriv (deriv h) r = -g r := (ae_restrict_iff' measurableSet_Ioi).mp hode
  have hder (a : ℝ) (ha : 0 < a) : deriv h a = deriv (physicalGreen g) a := by
    have hFTC (b : ℝ) (hab : a ≤ b) :
        (∫ r in a..b, g r) = deriv h a - deriv h b := by
      have he := (hac a b ha hab).integral_deriv_eq_sub
      have hh : (∫ r in a..b, deriv (deriv h) r) = ∫ r in a..b, -g r := by
        apply intervalIntegral.integral_congr_ae
        filter_upwards [hode'] with r hr hu
        rw [uIoc_of_le hab] at hu
        exact hr (ha.trans hu.1)
      rw [hh,intervalIntegral.integral_neg] at he
      linarith
    have hg' : IntegrableOn g (Ioi a) halfLineMeasure := hg.integrableOn.mono_set (by
      intro x hx; exact (lt_trans ha hx : 0 < x))
    -- Replace the restricted half-line measure by volume on the smaller ray.
    have hg'' : IntegrableOn g (Ioi a) (volume : Measure ℝ) := by
      change Integrable g (halfLineMeasure.restrict (Ioi a)) at hg'
      unfold halfLineMeasure at hg'
      rwa [Measure.restrict_restrict measurableSet_Ioi,
        inter_eq_left.mpr (Ioi_subset_Ioi (le_of_lt ha))] at hg'
    have hlim := intervalIntegral_tendsto_integral_Ioi a hg'' (show Tendsto (id : ℝ → ℝ) atTop atTop from tendsto_id)
    have hlim' : Tendsto (fun b : ℝ => ∫ r in a..b, g r) atTop (𝓝 (deriv h a)) := by
      refine (show Tendsto (fun b : ℝ => deriv h a - deriv h b) atTop (𝓝 (deriv h a)) by
        simpa using hslope.const_sub (deriv h a)).congr' ?_
      filter_upwards [eventually_ge_atTop a] with b hb using (hFTC b hb).symm
    rw [(physicalGreen_hasDerivAt g hg a).deriv]
    change _ = ∫ r in Ioi a, g r ∂halfLineMeasure
    rw [show halfLineMeasure.restrict (Ioi a) = volume.restrict (Ioi a) by
      unfold halfLineMeasure
      rw [Measure.restrict_restrict measurableSet_Ioi,
        inter_eq_left.mpr (Ioi_subset_Ioi ha.le)]]
    exact tendsto_nhds_unique hlim' hlim
  obtain ⟨c,hc⟩ := isOpen_Ioi.exists_eq_add_of_deriv_eq
    (convex_Ioi (0:ℝ)).isPreconnected hd
    (fun x _ => (physicalGreen_hasDerivAt g hg x).differentiableAt.differentiableWithinAt)
    (fun a ha => hder a ha)
  have ht : Tendsto (fun a : ℝ => physicalGreen g a + c) (𝓝[Ioi (0:ℝ)] 0) (𝓝 c) := by
    have hC : ContinuousWithinAt (physicalGreen g) (Ioi 0) 0 := (physicalGreen_hasDerivAt g hg 0).continuousAt.continuousWithinAt
    simpa [physicalGreen_zero] using hC.tendsto.add_const c
  have ht' : Tendsto (fun a : ℝ => physicalGreen g a + c) (𝓝[Ioi (0:ℝ)] 0) (𝓝 0) := by
    have hh : Tendsto h (𝓝[Ioi (0:ℝ)] 0) (𝓝 0) := by
      have H := hcont.tendsto
      rw [h0] at H
      exact H
    have hev : ∀ᶠ a in 𝓝[Ioi (0:ℝ)] 0, a ∈ Ioi 0 := self_mem_nhdsWithin
    exact hh.congr' (hev.mono (fun a ha => hc ha))
  have hz : c = 0 := tendsto_nhds_unique ht ht'
  intro x hx
  by_cases hx' : 0 < x
  · simpa [hz] using hc hx'
  · have he : x = 0 := le_antisymm (le_of_not_gt hx') hx
    simp [he,h0,physicalGreen_zero]

#print axioms reverse_physicalGreen
end HBL.V7.Item19
