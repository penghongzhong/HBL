import HBL.V7.Env19CompactCutoff
import HBL.V7.Env19Fubini

/-! Arbitrary smooth cutoff: remove the real-channel product-integrability
premise by the actual logarithmic-kernel bound and transport the original
fixed-cutoff affine charge. This module only addresses the charge, not the
remaining distributional and three-dimensional operator identifications. -/
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ContDiff
namespace HBL.V7.Env19General
open HBL.Modulation HBL.Modulation.AffineTail
open HBL.V7.Env19 HBL.V7.Env19Fubini

theorem compact_difference_bounded
    (d : ℝ → ℝ) (hd : Continuous d)
    (hlo : ∀ x ≤ (1 : ℝ), d x = 0)
    (hhi : ∀ x ≥ (2 : ℝ), d x = 0) :
    ∃ B : ℝ, ∀ x, |d x| ≤ B := by
  obtain ⟨a, _ha, hmax⟩ := isCompact_Icc.exists_isMaxOn
    (nonempty_Icc.mpr (by norm_num : (1 : ℝ) ≤ 2)) hd.abs.continuousOn
  refine ⟨|d a|, ?_⟩
  intro x
  by_cases h1 : x ≤ 1
  · rw [hlo x h1, abs_zero]
    exact abs_nonneg _
  by_cases h2 : 2 ≤ x
  · rw [hhi x h2, abs_zero]
    exact abs_nonneg _
  exact hmax ⟨le_of_lt (lt_of_not_ge h1), le_of_lt (lt_of_not_ge h2)⟩

theorem actual_plus_compact_charge_zero
    (d : ℝ → ℝ) (hd : ContDiff ℝ ∞ d)
    (hlo : ∀ x ≤ (1 : ℝ), d x = 0)
    (hhi : ∀ x ≥ (2 : ℝ), d x = 0) :
    IntegrableOn (fun r => resonancePlus r * hPlusApply d r) (Ioi 0) ∧
      (∫ r in Ioi (0 : ℝ), resonancePlus r * hPlusApply d r) = 0 := by
  obtain ⟨B, hB⟩ := compact_difference_bounded d hd.continuous hlo hhi
  exact plus_compact_charge_zero d hd hlo hhi
    (bounded_real_pairing_integrable d hd.continuous.measurable B hB)

private theorem second_add
    (q d : ℝ → ℝ) (hq : ContDiff ℝ ∞ q) (hd : ContDiff ℝ ∞ d) :
    deriv (deriv (fun r => q r + d r)) =
      fun r => deriv (deriv q) r + deriv (deriv d) r := by
  have hq1 := (contDiff_infty_iff_deriv.mp hq).2
  have hd1 := (contDiff_infty_iff_deriv.mp hd).2
  have he : deriv (fun r => q r + d r) = fun r => deriv q r + deriv d r := by
    funext r
    exact ((((contDiff_infty_iff_deriv.mp hq).1 r).hasDerivAt).add
      (((contDiff_infty_iff_deriv.mp hd).1 r).hasDerivAt)).deriv
  rw [he]
  funext r
  exact ((((contDiff_infty_iff_deriv.mp hq1).1 r).hasDerivAt).add
    (((contDiff_infty_iff_deriv.mp hd1).1 r).hasDerivAt)).deriv

theorem weighted_nonlocal_add_ae
    (q d : ℝ → ℝ)
    (hq : Integrable (Function.uncurry (fun r rho =>
      resonancePlus r * hartreeKernel r rho * q rho))
      (halfLineMeasure.prod halfLineMeasure))
    (hd : Integrable (Function.uncurry (fun r rho =>
      resonancePlus r * hartreeKernel r rho * d rho))
      (halfLineMeasure.prod halfLineMeasure)) :
    (fun r => resonancePlus r * nonlocalApply (fun x => q x + d x) r)
      =ᵐ[halfLineMeasure] (fun r => resonancePlus r * nonlocalApply q r +
        resonancePlus r * nonlocalApply d r) := by
  filter_upwards [hq.prod_right_ae, hd.prod_right_ae] with r hqr hdr
  change Integrable (fun rho => resonancePlus r * hartreeKernel r rho * q rho)
      halfLineMeasure at hqr
  change Integrable (fun rho => resonancePlus r * hartreeKernel r rho * d rho)
      halfLineMeasure at hdr
  unfold nonlocalApply
  change resonancePlus r * (∫ rho, hartreeKernel r rho * (q rho + d rho) ∂halfLineMeasure) =
    resonancePlus r * (∫ rho, hartreeKernel r rho * q rho ∂halfLineMeasure) +
      resonancePlus r * (∫ rho, hartreeKernel r rho * d rho ∂halfLineMeasure)
  calc
    resonancePlus r * (∫ rho, hartreeKernel r rho * (q rho + d rho) ∂halfLineMeasure) =
      ∫ rho, resonancePlus r * hartreeKernel r rho * q rho +
        resonancePlus r * hartreeKernel r rho * d rho ∂halfLineMeasure := by
          rw [← integral_const_mul]
          apply integral_congr_ae
          filter_upwards with rho
          ring
    _ = (∫ rho, resonancePlus r * hartreeKernel r rho * q rho ∂halfLineMeasure) +
        (∫ rho, resonancePlus r * hartreeKernel r rho * d rho ∂halfLineMeasure) :=
      integral_add hqr hdr
    _ = _ := by
      have hQ : (∫ rho, resonancePlus r * hartreeKernel r rho * q rho ∂halfLineMeasure) =
          resonancePlus r * (∫ rho, hartreeKernel r rho * q rho ∂halfLineMeasure) := by
        rw [← integral_const_mul]
        apply integral_congr_ae
        filter_upwards with rho
        ring
      have hD : (∫ rho, resonancePlus r * hartreeKernel r rho * d rho ∂halfLineMeasure) =
          resonancePlus r * (∫ rho, hartreeKernel r rho * d rho ∂halfLineMeasure) := by
        rw [← integral_const_mul]
        apply integral_congr_ae
        filter_upwards with rho
        ring
      rw [hQ, hD]

theorem general_cutoff_charge
    (ch : HartreeChannel) (chi : ℝ → ℝ)
    (hc : ContDiff ℝ ∞ chi)
    (hlo : ∀ x ≤ (1 : ℝ), chi x = 0)
    (hhi : ∀ x ≥ (2 : ℝ), chi x = 1) :
    IntegrableOn (fun r => channelResonance ch r *
      channelApply ch (fun x => chi x * x) r) (Ioi 0) ∧
    channelPairing ch (channelApply ch (fun x => chi x * x)) = -channelLimit ch := by
  let d : ℝ → ℝ := fun r => chi r * r - model r
  obtain ⟨hd, hdl, hdh⟩ := cutoff_difference chi hc hlo hhi
  change ContDiff ℝ ∞ d at hd
  change ∀ x ≤ (1 : ℝ), d x = 0 at hdl
  change ∀ x ≥ (2 : ℝ), d x = 0 at hdh
  have hq : (fun r => chi r * r) = fun r => model r + d r := by
    funext r
    dsimp [d]
    ring
  have hs := second_add model d model_contDiff_infty hd
  have hfix := channel_affine_density_integrableOn ch
  have hval := channel_affine_pairing_eq_neg_limit ch
  have hzero : IntegrableOn (fun r => channelResonance ch r * channelApply ch d r) (Ioi 0) ∧
      channelPairing ch (channelApply ch d) = 0 := by
    cases ch with
    | minus => exact minus_compact_charge_zero d hd hdl hdh
    | plus => exact actual_plus_compact_charge_zero d hd hdl hdh
  have hsum : (fun r => channelResonance ch r *
      channelApply ch (fun x => model x + d x) r)
      =ᵐ[halfLineMeasure]
      (fun r => channelResonance ch r * channelAffineSource ch r +
        channelResonance ch r * channelApply ch d r) := by
    cases ch with
    | minus =>
      filter_upwards with r
      simp only [channelResonance, channelApply, channelAffineSource, hMinusApply, hs]
      ring
    | plus =>
      obtain ⟨B, hB⟩ := compact_difference_bounded d hd.continuous hdl hdh
      have hprod := bounded_real_pairing_integrable d hd.continuous.measurable B hB
      have hn := weighted_nonlocal_add_ae model d hartree_scale_affine_product_integrable hprod
      filter_upwards [hn] with r hr
      change resonancePlus r * nonlocalApply (fun x => model x + d x) r =
        resonancePlus r * nonlocalApply model r + resonancePlus r * nonlocalApply d r at hr
      simp only [channelResonance, channelApply, channelAffineSource, hPlusApply, hs]
      linear_combination -hr
  rw [hq]
  refine ⟨(hfix.add hzero.1).congr hsum.symm, ?_⟩
  change (∫ r, channelResonance ch r *
      channelApply ch (fun x => model x + d x) r ∂halfLineMeasure) = -channelLimit ch
  rw [integral_congr_ae hsum]
  calc
    (∫ r, channelResonance ch r * channelAffineSource ch r +
      channelResonance ch r * channelApply ch d r ∂halfLineMeasure) =
      channelPairing ch (channelAffineSource ch) + channelPairing ch (channelApply ch d) := by
        simpa only [channelPairing, Pi.add_apply] using integral_add hfix hzero.1
    _ = -channelLimit ch := by rw [hval, hzero.2, add_zero]

#print axioms compact_difference_bounded
#print axioms actual_plus_compact_charge_zero
#print axioms weighted_nonlocal_add_ae
#print axioms general_cutoff_charge
end HBL.V7.Env19General
