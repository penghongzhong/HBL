import HBL.AffineTailLemmaClosed
import HBL.AffineTailMinusFiniteGreen
import Mathlib.Tactic

noncomputable section
open Filter MeasureTheory Set
open scoped Topology ContDiff
namespace HBL.Modulation.AffineTail

theorem general_minus_charge_finite (q : ℝ → ℝ) (hq : ContDiff ℝ ∞ q)
    (h0 : q 0 = 0) (hD0 : deriv q 0 = 0) (R : ℝ) :
    (∫ r in (0 : ℝ)..R,
      resonanceMinus r * hMinusApply q r) =
      greenBoundary resonanceMinus (deriv resonanceMinus)
        q (deriv q) R := by
  have hpsi : ContDiff ℝ ∞ resonanceMinus :=
    radialResonanceMinus_contDiff_infty
  have hpsi1 : ContDiff ℝ ∞ (deriv resonanceMinus) :=
    (contDiff_infty_iff_deriv.mp hpsi).2
  have hpsi2 : ContDiff ℝ ∞ (deriv (deriv resonanceMinus)) :=
    (contDiff_infty_iff_deriv.mp hpsi1).2
  have hq1 : ContDiff ℝ ∞ (deriv q) :=
    (contDiff_infty_iff_deriv.mp hq).2
  have hq2 : ContDiff ℝ ∞ (deriv (deriv q)) :=
    (contDiff_infty_iff_deriv.mp hq1).2
  have hpBase : Continuous (fun r : ℝ => 1 + r ^ 2) :=
    continuous_const.add (continuous_id.pow 2)
  have hpNZ (r : ℝ) : ((1 + r ^ 2) ^ 2 : ℝ) ≠ 0 := by
    positivity
  have hp : Continuous potential := by
    unfold potential
    exact continuous_const.div (hpBase.pow 2) hpNZ
  have hlocCont :
      Continuous (fun r : ℝ =>
        resonanceMinus r *
          ((-deriv (deriv q) r) - potential r * q r) -
        (((-deriv (deriv resonanceMinus) r) -
          potential r * resonanceMinus r) * q r)) :=
    (hpsi.continuous.mul
      (hq2.continuous.neg.sub (hp.mul hq.continuous))).sub
      ((hpsi2.continuous.neg.sub (hp.mul hpsi.continuous)).mul
        hq.continuous)
  have hlocInt : IntervalIntegrable
      (fun r : ℝ =>
        resonanceMinus r *
          ((-deriv (deriv q) r) - potential r * q r) -
        (((-deriv (deriv resonanceMinus) r) -
          potential r * resonanceMinus r) * q r))
      volume 0 R :=
    hlocCont.intervalIntegrable 0 R
  have hpsiD (r : ℝ) :
      HasDerivAt resonanceMinus (deriv resonanceMinus r) r :=
    ((contDiff_infty_iff_deriv.mp hpsi).1 r).hasDerivAt
  have hpsiDD (r : ℝ) :
      HasDerivAt (deriv resonanceMinus)
        (deriv (deriv resonanceMinus) r) r :=
    ((contDiff_infty_iff_deriv.mp hpsi1).1 r).hasDerivAt
  have hqD (r : ℝ) : HasDerivAt q (deriv q r) r :=
    ((contDiff_infty_iff_deriv.mp hq).1 r).hasDerivAt
  have hqDD (r : ℝ) :
      HasDerivAt (deriv q) (deriv (deriv q) r) r :=
    ((contDiff_infty_iff_deriv.mp hq1).1 r).hasDerivAt
  have hrewrite :
      (fun r : ℝ =>
        resonanceMinus r *
          ((-deriv (deriv q) r) - potential r * q r) -
        (((-deriv (deriv resonanceMinus) r) -
          potential r * resonanceMinus r) * q r)) =
      (fun r : ℝ => resonanceMinus r * hMinusApply q r) := by
    funext r
    have hz := hMinus_resonanceMinus_zero r
    change -deriv (deriv resonanceMinus) r -
      potential r * resonanceMinus r = 0 at hz
    simp only [hMinusApply, hz, zero_mul, sub_zero]
  have hmain := green_localSchrodinger (0 : ℝ) R potential
    resonanceMinus (deriv resonanceMinus)
    (deriv (deriv resonanceMinus))
    q (deriv q) (deriv (deriv q))
    hpsiD hpsiDD hqD hqDD hlocInt
  rw [hrewrite] at hmain
  have hb : greenBoundary resonanceMinus (deriv resonanceMinus) q (deriv q) 0 = 0 := by
    simp [greenBoundary,h0,hD0]
  simpa only [hb, sub_zero] using hmain


theorem general_minus_tail_derivatives (q : ℝ → ℝ) (R : ℝ)
    (hq : ∀ r, R < r → q r = r) (r : ℝ) (hr : R < r) :
    deriv q r = 1 ∧ deriv (deriv q) r = 0 := by
  have hd (t : ℝ) (ht : R < t) : deriv q t = 1 := by
    have h : HasDerivAt q 1 t := by
      apply (hasDerivAt_id t).congr_of_eventuallyEq
      filter_upwards [lt_mem_nhds ht] with x hx
      exact hq x hx
    exact h.deriv
  have hdd : HasDerivAt (deriv q) 0 r := by
    apply (hasDerivAt_const r (1 : ℝ)).congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds hr] with x hx
    exact hd x hx
  exact ⟨hd r hr,hdd.deriv⟩

theorem general_minus_charge (q : ℝ → ℝ) (hq : ContDiff ℝ ∞ q)
    (h0 : q 0 = 0) (hD0 : deriv q 0 = 0)
    (R : ℝ) (hR : 2 ≤ R) (hfar : ∀ r, R < r → q r = r) :
    IntegrableOn (fun r => resonanceMinus r * hMinusApply q r) (Ioi 0) ∧
      channelPairing HartreeChannel.minus (hMinusApply q) = -1 := by
  have hq1 := (contDiff_infty_iff_deriv.mp hq).2
  have hq2 := (contDiff_infty_iff_deriv.mp hq1).2
  have hcont : Continuous (fun r => resonanceMinus r * hMinusApply q r) := by
    unfold hMinusApply
    exact radialResonanceMinus_contDiff_infty.continuous.mul
      (hq2.continuous.neg.sub (potential_continuous.mul hq.continuous))
  have hcompact : IntegrableOn (fun r => resonanceMinus r * hMinusApply q r)
      (Ioc 0 R) :=
    (hcont.continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
  have hmajor : IntegrableOn (fun r : ℝ => 3*(1+r^2)⁻¹) (Ioi R) :=
    (integrable_inv_one_add_sq.const_mul 3).integrableOn
  have htail : IntegrableOn (fun r => resonanceMinus r * hMinusApply q r)
      (Ioi R) := by
    refine hmajor.mono' hcont.aestronglyMeasurable.restrict ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    have hr2 : 2 < r := hR.trans_lt hr
    have he : resonanceMinus r * hMinusApply q r = hMinusAffineDensity r := by
      rw [hMinusAffineDensity_far r hr2]
      unfold hMinusApply
      rw [(general_minus_tail_derivatives q R hfar r hr).2,hfar r hr]
      ring
    rw [he]
    exact hMinusAffineDensity_norm_far_le r hr2
  have hint : IntegrableOn (fun r => resonanceMinus r * hMinusApply q r)
      (Ioi 0) := by
    rw [← Ioc_union_Ioi_eq_Ioi (show 0 ≤ R by linarith)]
    exact hcompact.union htail
  refine ⟨hint,?_⟩
  have hIntegral := intervalIntegral_tendsto_integral_Ioi (0 : ℝ) hint tendsto_id
  have hLimit : Tendsto (fun r => ∫ x in (0 : ℝ)..r,
      resonanceMinus x * hMinusApply q x) atTop (𝓝 (-1 : ℝ)) := by
    apply hMinus_charge_interval_tendsto_neg_one.congr'
    filter_upwards [eventually_gt_atTop R] with r hr
    rw [hMinus_charge_finite r,general_minus_charge_finite q hq h0 hD0 r]
    unfold greenBoundary
    rw [(general_minus_tail_derivatives q R hfar r hr).1,hfar r hr,
      model_eq_id_of_two_le r (hR.trans hr.le),
      model_deriv_eq_one_of_two_lt r (hR.trans_lt hr)]
  exact tendsto_nhds_unique hIntegral hLimit

#print axioms general_minus_charge_finite
#print axioms general_minus_tail_derivatives
#print axioms general_minus_charge
end HBL.Modulation.AffineTail
