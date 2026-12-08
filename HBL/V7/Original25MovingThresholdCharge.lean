import HBL.V7.GeneralPlusAffineCharge
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic

/-! Candidate for original v7 corollary 25. Both operators are the actual
half-line differential/nonlocal operators. The full Green pairing vanishes
for compact Dirichlet profiles; repeated time differentiation is performed
on the actual moving cutoff rather than postulated. -/
noncomputable section
open MeasureTheory Set Filter
open scoped ContDiff Topology
namespace HBL.V7.Original25
open HBL.Modulation HBL.Modulation.AffineTail HBL.Modulation.Monopole HBL.L2Kernel

private theorem zero_deriv_tail (q : ℝ → ℝ) (R : ℝ)
    (hq : ∀ r > R, q r = 0) (r : ℝ) (hr : R < r) :
    deriv q r = 0 ∧ deriv (deriv q) r = 0 := by
  have hd (t : ℝ) (ht : R < t) : deriv q t = 0 := by
    apply HasDerivAt.deriv
    apply (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds ht] with x hx
    exact hq x hx
  refine ⟨hd r hr, ?_⟩
  apply HasDerivAt.deriv
  apply (hasDerivAt_const r (0 : ℝ)).congr_of_eventuallyEq
  filter_upwards [lt_mem_nhds hr] with x hx
  exact hd x hx

private theorem compact_integrable (q : ℝ → ℝ) (R : ℝ)
    (hR : 0 ≤ R) (hc : Continuous q) (hf : ∀ r > R, q r = 0) :
    IntegrableOn q (Ioi 0) := by
  have h1 : IntegrableOn q (Ioc 0 R) :=
    hc.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have h2 : IntegrableOn q (Ioi R) := by
    refine integrableOn_zero.congr_fun ?_ measurableSet_Ioi
    intro r hr
    exact (hf r hr).symm
  rw [← Ioc_union_Ioi_eq_Ioi hR]
  exact h1.union h2

private def wronskianDensity (p q : ℝ → ℝ) (r : ℝ) : ℝ :=
  p r * (-deriv (deriv q) r) - (-deriv (deriv p) r) * q r

private theorem compact_green_charge (p q : ℝ → ℝ)
    (hp : ContDiff ℝ ∞ p) (hq : ContDiff ℝ ∞ q)
    (hp0 : p 0 = 0) (hq0 : q 0 = 0)
    (R : ℝ) (hR : 0 ≤ R) (hfar : ∀ r > R, q r = 0) :
    IntegrableOn (wronskianDensity p q) (Ioi 0) ∧
    (∫ r in Ioi (0 : ℝ), wronskianDensity p q r) = 0 := by
  have hp1 := (contDiff_infty_iff_deriv.mp hp).2
  have hp2 := (contDiff_infty_iff_deriv.mp hp1).2
  have hq1 := (contDiff_infty_iff_deriv.mp hq).2
  have hq2 := (contDiff_infty_iff_deriv.mp hq1).2
  have hc : Continuous (wronskianDensity p q) :=
    (hp.continuous.mul hq2.continuous.neg).sub (hp2.continuous.neg.mul hq.continuous)
  have hd (r : ℝ) (hr : R < r) : wronskianDensity p q r = 0 := by
    unfold wronskianDensity
    rw [(zero_deriv_tail q R hfar r hr).2, hfar r hr]
    ring
  have hi := compact_integrable _ R hR hc hd
  refine ⟨hi, ?_⟩
  have hlim := intervalIntegral_tendsto_integral_Ioi (0 : ℝ) hi tendsto_id
  have hf (T : ℝ) (hT : R < T) :
      (∫ r in (0 : ℝ)..T, wronskianDensity p q r) = 0 := by
    have h := green_secondDerivative 0 T p (deriv p) (deriv (deriv p))
      q (deriv q) (deriv (deriv q))
      (fun r => ((contDiff_infty_iff_deriv.mp hp).1 r).hasDerivAt)
      (fun r => ((contDiff_infty_iff_deriv.mp hp1).1 r).hasDerivAt)
      (fun r => ((contDiff_infty_iff_deriv.mp hq).1 r).hasDerivAt)
      (fun r => ((contDiff_infty_iff_deriv.mp hq1).1 r).hasDerivAt)
      (hc.intervalIntegrable 0 T)
    change (∫ r in (0 : ℝ)..T, wronskianDensity p q r) = _ at h
    rw [h]
    simp [greenBoundary, hp0, hq0, hfar T hT, (zero_deriv_tail q R hfar T hT).1]
  have hz : Tendsto (fun T => ∫ r in (0 : ℝ)..T, wronskianDensity p q r)
      atTop (𝓝 (0 : ℝ)) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop R] with T hT
    exact (hf T hT).symm
  exact tendsto_nhds_unique hlim hz

private theorem compact_conjugate_memLp (q : ℝ → ℝ) (R : ℝ)
    (hR : 0 ≤ R) (hq : Continuous q) (hf : ∀ r > R, q r = 0) :
    MemLp (fun r => weightedGreenDecay r * q r) 2 halfLineMeasure := by
  have hc := weightedGreenDecay_continuous.mul hq
  apply (memLp_two_iff_integrable_sq hc.aestronglyMeasurable.restrict).2
  exact compact_integrable _ R hR (hc.pow 2) (by
    intro r hr
    simp [hf r hr])

/-- Exact compact Dirichlet Green charge for both actual channels. -/
theorem compact_channel_charge (ch : HartreeChannel) (q : ℝ → ℝ)
    (hq : ContDiff ℝ ∞ q) (hq0 : q 0 = 0)
    (R : ℝ) (hR : 0 ≤ R) (hf : ∀ r > R, q r = 0) :
    IntegrableOn (fun r => channelResonance ch r * channelApply ch q r) (Ioi 0) ∧
    channelPairing ch (channelApply ch q) = 0 := by
  cases ch
  · have h := compact_green_charge resonanceMinus q
      radialResonanceMinus_contDiff_infty hq (by simp) hq0 R hR hf
    have he : (fun r => resonanceMinus r * hMinusApply q r) =
        wronskianDensity resonanceMinus q := by
      funext r
      have hz := hMinus_resonanceMinus_zero r
      unfold hMinusApply at hz ⊢
      unfold wronskianDensity
      linear_combination q r * hz
    change IntegrableOn (fun r => resonanceMinus r * hMinusApply q r) (Ioi 0) ∧
      (∫ r in Ioi (0 : ℝ), resonanceMinus r * hMinusApply q r) = 0
    rw [he]
    exact h
  · have h := compact_green_charge resonancePlus q
      resonancePlus_contDiff_infty hq resonancePlus_zero hq0 R hR hf
    have hqL := compact_conjugate_memLp q R hR hq.continuous hf
    have hpL := scale_resonance_conjugate_memLp
    have h1 := hartree_pairing_integrable_of_weighted_memLp resonancePlus q hpL hqL
    have h2 := hartree_pairing_integrable_of_weighted_memLp q resonancePlus hqL hpL
    have hp := hartree_pairing_eq_of_weighted_memLp resonancePlus q hpL hqL
    have he : (fun r => resonancePlus r * hPlusApply q r) =ᵐ[halfLineMeasure]
        fun r => wronskianDensity resonancePlus q r +
          (q r * nonlocalApply resonancePlus r - resonancePlus r * nonlocalApply q r) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
      have hz := hPlus_resonancePlus_zero r hr
      unfold hPlusApply at hz ⊢
      unfold wronskianDensity
      linear_combination q r * hz
    change IntegrableOn (fun r => resonancePlus r * hPlusApply q r) (Ioi 0) ∧
      (∫ r in Ioi (0 : ℝ), resonancePlus r * hPlusApply q r) = 0
    refine ⟨(h.1.add (h2.sub h1)).congr he.symm, ?_⟩
    calc
      _ = ∫ r, wronskianDensity resonancePlus q r +
        (q r * nonlocalApply resonancePlus r - resonancePlus r * nonlocalApply q r)
          ∂halfLineMeasure := integral_congr_ae he
      _ = (∫ r, wronskianDensity resonancePlus q r ∂halfLineMeasure) +
          ∫ r, (q r * nonlocalApply resonancePlus r - resonancePlus r * nonlocalApply q r)
            ∂halfLineMeasure := integral_add h.1 (h2.sub h1)
      _ = 0 := by
        have hsub : (∫ r, (q r * nonlocalApply resonancePlus r -
          resonancePlus r * nonlocalApply q r) ∂halfLineMeasure) =
          (∫ r, q r * nonlocalApply resonancePlus r ∂halfLineMeasure) -
          (∫ r, resonancePlus r * nonlocalApply q r ∂halfLineMeasure) :=
          integral_sub h2 h1
        have hzero : (∫ r, wronskianDensity resonancePlus q r ∂halfLineMeasure) = 0 := h.2
        have hpair : (∫ r, resonancePlus r * nonlocalApply q r ∂halfLineMeasure) =
          (∫ r, q r * nonlocalApply resonancePlus r ∂halfLineMeasure) := hp
        rw [hsub, hzero, hpair]
        ring

def cutoffProfile (eta b : ℝ → ℝ) (R r : ℝ) : ℝ := eta (r / R) * b r

private theorem cutoff_charge (ch : HartreeChannel) (eta b : ℝ → ℝ)
    (he : ContDiff ℝ ∞ eta) (hb : ContDiff ℝ ∞ b) (hb0 : b 0 = 0)
    (hfar : ∀ r > 2, eta r = 0) (R : ℝ) (hR : 0 < R) :
    IntegrableOn (fun r => channelResonance ch r *
      channelApply ch (cutoffProfile eta b R) r) (Ioi 0) ∧
    channelPairing ch (channelApply ch (cutoffProfile eta b R)) = 0 := by
  refine compact_channel_charge ch _ ((he.comp (contDiff_id.div_const R)).mul hb)
    (by simp [cutoffProfile, hb0]) (2 * R) (by positivity) ?_
  intro r hr
  simp [cutoffProfile, hfar _ ((lt_div_iff₀ hR).2 hr)]

private theorem cutoff_residual_constant (ch : HartreeChannel) (eta b f : ℝ → ℝ)
    (he : ContDiff ℝ ∞ eta) (hb : ContDiff ℝ ∞ b) (hb0 : b 0 = 0)
    (hfar : ∀ r > 2, eta r = 0)
    (hi : IntegrableOn (fun r => channelResonance ch r * f r) (Ioi 0))
    (R : ℝ) (hR : 0 < R) :
    channelPairing ch (fun r => f r - channelApply ch (cutoffProfile eta b R) r) =
      channelPairing ch f := by
  have h := cutoff_charge ch eta b he hb hb0 hfar R hR
  unfold channelPairing at h ⊢
  simp only [mul_sub]
  rw [integral_sub hi h.1, h.2, sub_zero]

def etaIter : ℕ → (ℝ → ℝ) → (ℝ → ℝ)
  | 0, e => e
  | n+1, e => fun r => -r * deriv (etaIter n e) r

private theorem etaIter_smooth (n : ℕ) (eta : ℝ → ℝ) (he : ContDiff ℝ ∞ eta) :
    ContDiff ℝ ∞ (etaIter n eta) := by
  induction n with
  | zero => exact he
  | succ n ih =>
    exact contDiff_id.neg.mul (contDiff_infty_iff_deriv.mp ih).2

private theorem etaIter_tail (n : ℕ) (eta : ℝ → ℝ)
    (hf : ∀ r > 2, eta r = 0) : ∀ r > 2, etaIter n eta r = 0 := by
  induction n with
  | zero => exact hf
  | succ n ih =>
    intro r hr
    simp only [etaIter, (zero_deriv_tail _ 2 ih r hr).1, mul_zero]

/-- Actual recursive application of the time Euler derivative to the
moving cutoff profile. The spatial point is kept fixed in each derivative. -/
def timeProfile (eta b : ℝ → ℝ) (k : ℝ) : ℕ → ℝ → ℝ → ℝ
  | 0, s, r => cutoffProfile eta b (s ^ k) r
  | n+1, s, r => s * deriv (fun t => timeProfile eta b k n t r) s

private theorem timeProfile_exact (eta b : ℝ → ℝ) (he : ContDiff ℝ ∞ eta)
    (k : ℝ) (n : ℕ) :
    ∀ (s : ℝ), 0 < s → ∀ r : ℝ,
      timeProfile eta b k n s r = k^n * (etaIter n eta (r / s^k) * b r) := by
  induction n with
  | zero =>
    intro s _ r
    simp [timeProfile, etaIter, cutoffProfile]
  | succ n ih =>
    intro s hs r
    have hsK : 0 < s ^ k := Real.rpow_pos_of_pos hs k
    have hpow := Real.hasDerivAt_rpow_const (x := s) (p := k) (Or.inl hs.ne')
    have hd := (hasDerivAt_const s r).fun_div hpow hsK.ne'
    have harg : HasDerivAt (fun t : ℝ => r / t ^ k)
        (-(r * (k * s ^ (k-1))) / (s ^ k)^2) s := by
      simpa only [zero_mul, zero_sub] using hd
    have hinner := ((contDiff_infty_iff_deriv.mp (etaIter_smooth n eta he)).1
      (r / s^k)).hasDerivAt.comp s harg
    have hmodel := (hinner.mul_const (b r)).const_mul (k^n)
    have hactual := hmodel.congr_of_eventuallyEq (by
      filter_upwards [lt_mem_nhds hs] with t ht
      first | exact ih t ht r | exact (ih t ht r).symm)
    have hder := hactual.deriv
    change s * deriv (fun t => timeProfile eta b k n t r) s = _
    rw [hder, etaIter, pow_succ]
    rw [Real.rpow_sub_one hs.ne']
    field_simp [hs.ne', hsK.ne'] <;> ring

/-- Original item 25 terminal candidate. The first conclusion is the
derivative of the actual residual pairing; the second is the actual
iterated Euler derivative of the moving profile, in both channels. -/
theorem original25_moving_threshold_charge
    (eta b : ℝ → ℝ) (he : ContDiff ℝ ∞ eta) (hb : ContDiff ℝ ∞ b)
    (hb0 : b 0 = 0) (hfar : ∀ r > 2, eta r = 0) :
    (∀ (ch : HartreeChannel) (f : ℝ → ℝ),
      IntegrableOn (fun r => channelResonance ch r * f r) (Ioi 0) →
      ∀ R : ℝ, 2 ≤ R →
      R * deriv (fun t => channelPairing ch
        (fun r => f r - channelApply ch (cutoffProfile eta b t) r)) R = 0) ∧
    (∀ (ch : HartreeChannel) (k : ℝ), 0 < k → ∀ (m : ℕ), 1 ≤ m →
      ∀ s : ℝ, 0 < s →
      channelPairing ch (channelApply ch (timeProfile eta b k m s)) = 0) := by
  constructor
  · intro ch f hf R hR
    have hRp : 0 < R := by linarith
    have hd : HasDerivAt (fun t => channelPairing ch
        (fun r => f r - channelApply ch (cutoffProfile eta b t) r)) 0 R := by
      apply (hasDerivAt_const R (channelPairing ch f)).congr_of_eventuallyEq
      filter_upwards [lt_mem_nhds hRp] with t ht
      exact cutoff_residual_constant ch eta b f he hb hb0 hfar hf t ht
    rw [hd.deriv, mul_zero]
  · intro ch k _ m _ s hs
    have heq : timeProfile eta b k m s = fun r =>
        k^m * (etaIter m eta (r / s^k) * b r) := by
      funext r
      exact timeProfile_exact eta b he k m s hs r
    rw [heq]
    have hsk : 0 < s ^ k := Real.rpow_pos_of_pos hs k
    apply (compact_channel_charge ch _
      (contDiff_const.mul (((etaIter_smooth m eta he).comp
        (contDiff_id.div_const (s^k))).mul hb))
      (by simp [hb0]) (2*s^k) (by positivity) ?_).2
    intro r hr
    have hr' : 2 < r / s^k := (lt_div_iff₀ hsk).2 hr
    simp [etaIter_tail m eta hfar _ hr']

#check @original25_moving_threshold_charge
#print axioms original25_moving_threshold_charge
end HBL.V7.Original25
