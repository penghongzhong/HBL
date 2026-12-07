import HBL.V7.GeneralMinusAffineCharge
import HBL.CompactPerturbationCharge
import HBL.WeightedPlusAffineComplete
import Mathlib.Tactic

noncomputable section
open Filter MeasureTheory Set
open scoped Topology ContDiff
namespace HBL.Modulation.AffineTail
open HBL.Modulation.Monopole

theorem general_affine_conjugate_memLp (q : ℝ → ℝ) (hq : Continuous q)
    (R : ℝ) (hR : 2 ≤ R) (hfar : ∀ r, R < r → q r = r) :
    MemLp (fun r => weightedGreenDecay r * q r) 2 halfLineMeasure := by
  let Q : ℝ → ℝ := fun r => weightedGreenDecay r * q r
  change MemLp Q 2 halfLineMeasure
  have hc : Continuous Q := weightedGreenDecay_continuous.mul hq
  have hQ (r : ℝ) (hr : R < r) : Q r = r * (1+r^2)⁻¹ := by
    unfold Q weightedGreenDecay
    rw [hfar r hr]
    ring
  have hcompact :
      IntegrableOn (fun r : ℝ => Q r ^ 2)
        (Ioc (0 : ℝ) R) :=
    (hc.pow 2).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hmajor :
      IntegrableOn (fun r : ℝ => (1 + r ^ 2)⁻¹) (Ioi R) :=
    integrable_inv_one_add_sq.integrableOn
  have htail :
      IntegrableOn (fun r : ℝ => Q r ^ 2) (Ioi R) := by
    refine hmajor.mono' (hc.pow 2).aestronglyMeasurable.restrict ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _),
      hQ r hr]
    have hden : 1 + r ^ 2 ≠ 0 := by positivity
    have hbound : r ^ 2 ≤ 1 + r ^ 2 := by linarith
    calc
      (r * (1 + r ^ 2)⁻¹) ^ 2 =
          r ^ 2 * (1 + r ^ 2)⁻¹ ^ 2 := by ring
      _ ≤ (1 + r ^ 2) * (1 + r ^ 2)⁻¹ ^ 2 :=
        mul_le_mul_of_nonneg_right hbound (sq_nonneg _)
      _ = (1 + r ^ 2)⁻¹ := by field_simp [hden]
  have hall :
      IntegrableOn (fun r : ℝ => Q r ^ 2) (Ioi 0) := by
    rw [← Ioc_union_Ioi_eq_Ioi (show (0 : ℝ) ≤ R by linarith)]
    exact hcompact.union htail
  apply (memLp_two_iff_integrable_sq hc.aestronglyMeasurable.restrict).2
  exact hall


theorem scale_resonance_conjugate_memLp :
    MemLp (fun r => weightedGreenDecay r * resonancePlus r) 2 halfLineMeasure := by
  have h := channelResonance_decay_memLp_two HartreeChannel.plus 2 (by norm_num)
  convert h using 1
  funext r
  change weightedGreenDecay r * resonancePlus r =
    resonancePlus r * affineJapaneseDecay 2 r
  unfold weightedGreenDecay affineJapaneseDecay
  rw [show -(2:ℝ)/2 = -1 by norm_num,Real.rpow_neg_one]
  ring

def generalPlusLocalCommutator (q : ℝ → ℝ) (r : ℝ) : ℝ :=
    resonancePlus r * hPlusLocalApply q r - hPlusLocalApply resonancePlus r * q r

theorem general_plus_commutator_continuous (q : ℝ → ℝ) (hq : ContDiff ℝ ∞ q) :
    Continuous (generalPlusLocalCommutator q) := by
  have hpsi := resonancePlus_contDiff_infty
  have hpsi1 := (contDiff_infty_iff_deriv.mp hpsi).2
  have hpsi2 := (contDiff_infty_iff_deriv.mp hpsi1).2
  have hq1 := (contDiff_infty_iff_deriv.mp hq).2
  have hq2 := (contDiff_infty_iff_deriv.mp hq1).2
  unfold generalPlusLocalCommutator hPlusLocalApply
  exact (hpsi.continuous.mul (hq2.continuous.neg.sub
    ((continuous_const.mul potential_continuous).mul hq.continuous))).sub
    ((hpsi2.continuous.neg.sub ((continuous_const.mul potential_continuous).mul
      hpsi.continuous)).mul hq.continuous)

theorem general_plus_local_commutator_finite (q : ℝ → ℝ)
    (hq : ContDiff ℝ ∞ q) (h0 : q 0 = 0) (hD0 : deriv q 0 = 0) (R : ℝ) :
    (∫ r in (0 : ℝ)..R, (generalPlusLocalCommutator q) r) =
      greenBoundary resonancePlus (deriv resonancePlus)
        q (deriv q) R := by
  have hpsi : ContDiff ℝ ∞ resonancePlus := resonancePlus_contDiff_infty
  have hpsi1 : ContDiff ℝ ∞ (deriv resonancePlus) :=
    (contDiff_infty_iff_deriv.mp hpsi).2
  have hq1 : ContDiff ℝ ∞ (deriv q) :=
    (contDiff_infty_iff_deriv.mp hq).2
  have hpsiD (r : ℝ) :
      HasDerivAt resonancePlus (deriv resonancePlus r) r :=
    ((contDiff_infty_iff_deriv.mp hpsi).1 r).hasDerivAt
  have hpsiDD (r : ℝ) :
      HasDerivAt (deriv resonancePlus)
        (deriv (deriv resonancePlus) r) r :=
    ((contDiff_infty_iff_deriv.mp hpsi1).1 r).hasDerivAt
  have hqD (r : ℝ) : HasDerivAt q (deriv q r) r :=
    ((contDiff_infty_iff_deriv.mp hq).1 r).hasDerivAt
  have hqDD (r : ℝ) :
      HasDerivAt (deriv q) (deriv (deriv q) r) r :=
    ((contDiff_infty_iff_deriv.mp hq1).1 r).hasDerivAt
  let V : ℝ → ℝ := fun r => 3 * potential r
  let f : ℝ → ℝ := fun r =>
    resonancePlus r *
        ((-deriv (deriv q) r) - V r * q r) -
      (((-deriv (deriv resonancePlus) r) -
        V r * resonancePlus r) * q r)
  have hrewrite : f = (generalPlusLocalCommutator q) := by
    funext r
    unfold f V generalPlusLocalCommutator hPlusLocalApply
    ring
  have hint : IntervalIntegrable f volume 0 R := by
    rw [hrewrite]
    exact (general_plus_commutator_continuous q hq).intervalIntegrable 0 R
  have hmain := green_localSchrodinger (0 : ℝ) R V
    resonancePlus (deriv resonancePlus) (deriv (deriv resonancePlus))
    q (deriv q) (deriv (deriv q))
    hpsiD hpsiDD hqD hqDD hint
  change (∫ r in (0 : ℝ)..R, f r) = _ at hmain
  rw [hrewrite] at hmain
  have hb : greenBoundary resonancePlus (deriv resonancePlus) q (deriv q) 0 = 0 := by
    simp [greenBoundary,h0,hD0]
  simpa only [hb, sub_zero] using hmain


theorem general_plus_local_density_integrable (q : ℝ → ℝ) (hq : ContDiff ℝ ∞ q)
    (R : ℝ) (hR : 2 ≤ R) (hfar : ∀ r, R < r → q r = r) :
    IntegrableOn (fun r => resonancePlus r * hPlusLocalApply q r) (Ioi 0) := by
  have hq1 := (contDiff_infty_iff_deriv.mp hq).2
  have hq2 := (contDiff_infty_iff_deriv.mp hq1).2
  have hc : Continuous (fun r => resonancePlus r * hPlusLocalApply q r) := by
    unfold hPlusLocalApply
    exact resonancePlus_contDiff_infty.continuous.mul (hq2.continuous.neg.sub
      ((continuous_const.mul potential_continuous).mul hq.continuous))
  have hcompact : IntegrableOn (fun r => resonancePlus r * hPlusLocalApply q r)
      (Ioc 0 R) := hc.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have htail : IntegrableOn (fun r => resonancePlus r * hPlusLocalApply q r)
      (Ioi R) := by
    refine (hPlusLocalAffineDensity_integrableOn.mono_set
      (Ioi_subset_Ioi (show (0:ℝ) ≤ R by linarith))).congr_fun ?_ measurableSet_Ioi
    intro r hr
    have hRr : 2 < r := hR.trans_lt hr
    change resonancePlus r * hPlusLocalApply model r = resonancePlus r * hPlusLocalApply q r
    unfold hPlusLocalApply
    rw [model_second_deriv_eq_zero_of_two_lt r hRr,model_eq_id_of_two_le r hRr.le,
      (general_minus_tail_derivatives q R hfar r hr).2,hfar r hr]
  rw [← Ioc_union_Ioi_eq_Ioi (show (0:ℝ) ≤ R by linarith)]
  exact hcompact.union htail

theorem general_plus_charge (q : ℝ → ℝ) (hq : ContDiff ℝ ∞ q)
    (h0 : q 0 = 0) (hD0 : deriv q 0 = 0)
    (R : ℝ) (hR : 2 ≤ R) (hfar : ∀ r, R < r → q r = r) :
    IntegrableOn (fun r => resonancePlus r * hPlusApply q r) (Ioi 0) ∧
      channelPairing HartreeChannel.plus (hPlusApply q) = 1/2 := by
  have hqL := general_affine_conjugate_memLp q hq.continuous R hR hfar
  have hp := scale_resonance_conjugate_memLp
  have hl := general_plus_local_density_integrable q hq R hR hfar
  have hn1 := hartree_pairing_integrable_of_weighted_memLp resonancePlus q hp hqL
  have hn2 := hartree_pairing_integrable_of_weighted_memLp q resonancePlus hqL hp
  have hpair := hartree_pairing_eq_of_weighted_memLp resonancePlus q hp hqL
  have hcEq (r : ℝ) (hr : 0 < r) :
      generalPlusLocalCommutator q r =
        resonancePlus r * hPlusLocalApply q r - q r * nonlocalApply resonancePlus r := by
    have hz := hPlus_resonancePlus_zero r hr
    rw [hPlusApply_eq_local_sub_nonlocal] at hz
    unfold generalPlusLocalCommutator
    have he : hPlusLocalApply resonancePlus r = nonlocalApply resonancePlus r := by linarith
    rw [he]
    ring
  have hc : IntegrableOn (generalPlusLocalCommutator q) (Ioi 0) := by
    refine (hl.sub hn2).congr_fun ?_ measurableSet_Ioi
    intro r hr
    exact (hcEq r hr).symm
  have hI := intervalIntegral_tendsto_integral_Ioi (0:ℝ) hc tendsto_id
  have hlim : Tendsto (fun r => ∫ x in (0:ℝ)..r, generalPlusLocalCommutator q x)
      atTop (𝓝 (1/2:ℝ)) := by
    apply greenBoundary_plus_tendsto_half.congr'
    filter_upwards [eventually_gt_atTop R] with r hr
    rw [general_plus_local_commutator_finite q hq h0 hD0 r]
    unfold greenBoundary
    rw [(general_minus_tail_derivatives q R hfar r hr).1,hfar r hr,
      model_eq_id_of_two_le r (hR.trans hr.le),
      model_deriv_eq_one_of_two_lt r (hR.trans_lt hr)]
  have hfull : (∫ r in Ioi (0:ℝ), generalPlusLocalCommutator q r) = 1/2 :=
    tendsto_nhds_unique hI hlim
  have hcommEq :
      (∫ r in Ioi (0:ℝ), generalPlusLocalCommutator q r) =
        ∫ r in Ioi (0:ℝ), resonancePlus r * hPlusLocalApply q r -
          q r * nonlocalApply resonancePlus r := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    exact hcEq r hr
  rw [hcommEq,integral_sub hl hn2] at hfull
  have hd : (fun r => resonancePlus r * hPlusApply q r) =
      fun r => resonancePlus r * hPlusLocalApply q r -
        resonancePlus r * nonlocalApply q r := by
    funext r
    rw [hPlusApply_eq_local_sub_nonlocal]
    ring
  refine ⟨?_,?_⟩
  · rw [hd]
    exact hl.sub hn1
  · change (∫ r in Ioi (0:ℝ), resonancePlus r * hPlusApply q r) = 1/2
    rw [hd,integral_sub hl hn1]
    linarith

#print axioms general_affine_conjugate_memLp
#print axioms scale_resonance_conjugate_memLp
#print axioms general_plus_commutator_continuous
#print axioms general_plus_local_commutator_finite
#print axioms general_plus_local_density_integrable
#print axioms general_plus_charge
end HBL.Modulation.AffineTail
