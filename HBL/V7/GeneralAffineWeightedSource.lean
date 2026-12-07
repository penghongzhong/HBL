import HBL.V7.GeneralPlusAffineCharge
import HBL.WeightedPlusAffineComplete

noncomputable section
open Set MeasureTheory
open scoped ContDiff
namespace HBL.Modulation.AffineTail
open HBL.Modulation.Monopole HBL.L2Kernel

/-- A continuous source agreeing with a weighted L2 source outside a
finite interval is itself in the same weighted L2 space. -/
theorem general_weighted_source_of_tail (sigma R : ℝ) (hR : 0 ≤ R)
    (f g : ℝ → ℝ) (hf : Continuous f) (hg : Continuous g)
    (hw : InWeightedL2 sigma g) (he : ∀ r, R < r → f r = g r) :
    InWeightedL2 sigma f := by
  have hc := (affineJapaneseWeight_continuous sigma).mul hf
  have hd := (affineJapaneseWeight_continuous sigma).mul hg
  have hgi : IntegrableOn (fun r => (affineJapaneseWeight sigma r * g r)^2)
      (Ioi 0) := (memLp_two_iff_integrable_sq hd.aestronglyMeasurable.restrict).1 hw
  have hcompact : IntegrableOn (fun r => (affineJapaneseWeight sigma r * f r)^2)
      (Ioc 0 R) := (hc.pow 2).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have htail : IntegrableOn (fun r => (affineJapaneseWeight sigma r * f r)^2)
      (Ioi R) := by
    refine (hgi.mono_set (Ioi_subset_Ioi hR)).congr_fun ?_ measurableSet_Ioi
    intro r hr
    change (affineJapaneseWeight sigma r * g r)^2 =
      (affineJapaneseWeight sigma r * f r)^2
    rw [he r hr]
  apply (memLp_two_iff_integrable_sq hc.aestronglyMeasurable.restrict).2
  rw [← Ioc_union_Ioi_eq_Ioi hR]
  exact hcompact.union htail

theorem general_minus_source_weighted (sigma R : ℝ) (hs : sigma ≤ 2)
    (hR : 2 ≤ R) (q : ℝ → ℝ) (hq : ContDiff ℝ ∞ q)
    (hfar : ∀ r, R < r → q r = r) :
    InWeightedL2 sigma (hMinusApply q) := by
  have hq1 := (contDiff_infty_iff_deriv.mp hq).2
  have hq2 := (contDiff_infty_iff_deriv.mp hq1).2
  have hc : Continuous (hMinusApply q) :=
    hq2.continuous.neg.sub (potential_continuous.mul hq.continuous)
  refine general_weighted_source_of_tail sigma R (by linarith)
    (hMinusApply q) (channelAffineSource HartreeChannel.minus) hc
    phaseAffineSource_continuous (phaseAffineSource_inWeightedL2 sigma hs) ?_
  intro r hr
  change hMinusApply q r = hMinusApply model r
  unfold hMinusApply
  rw [(general_minus_tail_derivatives q R hfar r hr).2,hfar r hr,
    model_second_deriv_eq_zero_of_two_lt r (hR.trans_lt hr),
    model_eq_id_of_two_le r (hR.trans hr.le)]

theorem general_plus_local_source_weighted (sigma R : ℝ) (hs : sigma ≤ 2)
    (hR : 2 ≤ R) (q : ℝ → ℝ) (hq : ContDiff ℝ ∞ q)
    (hfar : ∀ r, R < r → q r = r) :
    InWeightedL2 sigma (hPlusLocalApply q) := by
  have hq1 := (contDiff_infty_iff_deriv.mp hq).2
  have hq2 := (contDiff_infty_iff_deriv.mp hq1).2
  have hc : Continuous (hPlusLocalApply q) :=
    hq2.continuous.neg.sub ((continuous_const.mul potential_continuous).mul hq.continuous)
  have hm1 := (contDiff_infty_iff_deriv.mp model_contDiff_infty).2
  have hm2 := (contDiff_infty_iff_deriv.mp hm1).2
  have hm : Continuous (hPlusLocalApply model) :=
    hm2.continuous.neg.sub ((continuous_const.mul potential_continuous).mul model_contDiff_infty.continuous)
  refine general_weighted_source_of_tail sigma R (by linarith) _ _ hc hm
    (hPlusLocalAffineSource_inWeightedL2 sigma hs) ?_
  intro r hr
  unfold hPlusLocalApply
  rw [(general_minus_tail_derivatives q R hfar r hr).2,hfar r hr,
    model_second_deriv_eq_zero_of_two_lt r (hR.trans_lt hr),
    model_eq_id_of_two_le r (hR.trans hr.le)]

theorem general_nonlocal_source_weighted
    (sigma : ℝ) (hsigma : sigma ≤ 2) (q : ℝ → ℝ)
    (hq : MemLp (fun r => weightedGreenDecay r * q r) 2 halfLineMeasure) :
    InWeightedL2 sigma (nonlocalApply q) := by
  let f : RealL2 halfLineMeasure := hq.toLp (fun r => weightedGreenDecay r * q r)
  have hy : MemLp (weightedHartreePointwise f) 2 halfLineMeasure :=
    (Lp.memLp (weightedHartreeOperator f)).ae_eq
      (weightedHartreeOperator_ae_pointwise f)
  have hc : Continuous
      (fun r : ℝ =>
        affineJapaneseWeight sigma r * nonlocalApply q r) :=
    (affineJapaneseWeight_continuous sigma).mul
      (nonlocalApply_continuous_of_weighted_memLp q hq)
  unfold InWeightedL2
  refine hy.mono hc.aestronglyMeasurable.restrict ?_
  filter_upwards with r
  have hden : 1 + r ^ 2 ≠ 0 := by positivity
  have hw : 0 ≤ affineJapaneseWeight sigma r := by
    unfold affineJapaneseWeight
    positivity
  have hdec : 0 ≤ (1 + r ^ 2)⁻¹ := by positivity
  have hweight :
      affineJapaneseWeight sigma r ≤ 1 + r ^ 2 :=
    affineJapaneseWeight_le_one_add_sq sigma r hsigma
  have hratio0 :
      0 ≤ affineJapaneseWeight sigma r * (1 + r ^ 2)⁻¹ :=
    mul_nonneg hw hdec
  have hratio1 :
      affineJapaneseWeight sigma r * (1 + r ^ 2)⁻¹ ≤ 1 := by
    calc
      affineJapaneseWeight sigma r * (1 + r ^ 2)⁻¹ ≤
          (1 + r ^ 2) * (1 + r ^ 2)⁻¹ :=
        mul_le_mul_of_nonneg_right hweight hdec
      _ = 1 := by field_simp [hden]
  have hpoint :
      weightedHartreePointwise f r =
        (1 + r ^ 2) * nonlocalApply q r :=
    weightedHartreePointwise_conjugation q hq r
  have heq :
      affineJapaneseWeight sigma r * nonlocalApply q r =
        (affineJapaneseWeight sigma r * (1 + r ^ 2)⁻¹) *
          weightedHartreePointwise f r := by
    rw [hpoint]
    field_simp [hden]
  calc
    ‖affineJapaneseWeight sigma r * nonlocalApply q r‖ =
        (affineJapaneseWeight sigma r * (1 + r ^ 2)⁻¹) *
          ‖weightedHartreePointwise f r‖ := by
      rw [heq, norm_mul, Real.norm_eq_abs, abs_of_nonneg hratio0]
    _ ≤ 1 * ‖weightedHartreePointwise f r‖ :=
      mul_le_mul_of_nonneg_right hratio1 (norm_nonneg _)
    _ = ‖weightedHartreePointwise f r‖ := one_mul _

theorem general_channel_source_weighted (ch : HartreeChannel)
    (sigma R : ℝ) (hs : sigma ≤ 2) (hR : 2 ≤ R)
    (q : ℝ → ℝ) (hq : ContDiff ℝ ∞ q) (hfar : ∀ r, R < r → q r = r) :
    InWeightedL2 sigma (channelApply ch q) := by
  cases ch
  · exact general_minus_source_weighted sigma R hs hR q hq hfar
  · have hl := general_plus_local_source_weighted sigma R hs hR q hq hfar
    have hn := general_nonlocal_source_weighted sigma hs q
      (general_affine_conjugate_memLp q hq.continuous R hR hfar)
    unfold InWeightedL2 at hl hn ⊢
    have heq : (fun r => affineJapaneseWeight sigma r * channelApply HartreeChannel.plus q r) =
        (fun r => affineJapaneseWeight sigma r * hPlusLocalApply q r -
          affineJapaneseWeight sigma r * nonlocalApply q r) := by
      funext r
      change affineJapaneseWeight sigma r * hPlusApply q r = _
      rw [hPlusApply_eq_local_sub_nonlocal]
      ring
    rw [heq]
    exact hl.sub hn

theorem general_affine_corrected_source (ch : HartreeChannel)
    (sigma R : ℝ) (hslo : 1/2 < sigma) (hshi : sigma ≤ 2) (hR : 2 ≤ R)
    (q F : ℝ → ℝ) (hq : ContDiff ℝ ∞ q) (h0 : q 0 = 0)
    (hD0 : deriv q 0 = 0) (hfar : ∀ r, R < r → q r = r)
    (hF : InWeightedL2 sigma F) (a : ℝ) :
    InWeightedL2 sigma (fun r => F r - a * channelApply ch q r) ∧
    (channelPairing ch (fun r => F r - a * channelApply ch q r) = 0 ↔
      a = -channelPairing ch F / channelLimit ch) := by
  have hw := general_channel_source_weighted ch sigma R hshi hR q hq hfar
  have hp : channelPairing ch (channelApply ch q) = -channelLimit ch := by
    cases ch
    · exact (general_minus_charge q hq h0 hD0 R hR hfar).2
    · simpa [channelLimit, channelApply] using
        (general_plus_charge q hq h0 hD0 R hR hfar).2
  have hi := channel_data_pairing_integrableOn ch sigma hslo F hF
  have hj := channel_data_pairing_integrableOn ch sigma hslo (channelApply ch q) hw
  constructor
  · unfold InWeightedL2 at hF hw ⊢
    convert hF.sub (hw.const_mul a) using 1
    funext r
    simp only [Pi.sub_apply]
    ring
  · have heq : channelPairing ch (fun r => F r - a * channelApply ch q r) =
        channelPairing ch F + a * channelLimit ch := by
      unfold channelPairing at hp ⊢
      have he : (∫ r in Ioi (0:ℝ), channelResonance ch r * (F r - a * channelApply ch q r)) =
          ∫ r in Ioi (0:ℝ), channelResonance ch r * F r -
            a * (channelResonance ch r * channelApply ch q r) := by
        apply integral_congr_ae
        filter_upwards with r
        ring
      rw [he, integral_sub hi (hj.const_mul a), integral_const_mul, hp]
      ring
    rw [heq, eq_div_iff (channelLimit_ne_zero ch)]
    constructor <;> intro h <;> linarith

#print axioms general_weighted_source_of_tail
#print axioms general_minus_source_weighted
#print axioms general_plus_local_source_weighted
#print axioms general_nonlocal_source_weighted
#print axioms general_channel_source_weighted
#print axioms general_affine_corrected_source
end HBL.Modulation.AffineTail
