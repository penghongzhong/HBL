import HBL.V7.Original21CrossedNormalization
import HBL.V7.GlobalRealCorrectionScaling
import HBL.MonopoleProfileEquation

noncomputable section
open Set Filter MeasureTheory
open scoped ContDiff Topology
namespace HBL.V7.Item21
open HBL.Modulation.AffineTail HBL.Modulation.Monopole HBL.L2Kernel
open HBL.V7.Item19 HBL.V7.DirichletWeakSecondDerivative

def channelLower (ch : HartreeChannel) (u : ℝ → ℝ) : ℝ → ℝ :=
  channelPoissonSource ch u (fun _ => 0)

/-- Backgrounds on which both terms of the distributional channel act
on compactly supported smooth tests. No derivative of the background is used. -/
structure WeakBackground (ch : HartreeChannel) (u : ℝ → ℝ) : Prop where
  profile : LocallyIntegrableOn u (Ioi 0) volume
  lower : LocallyIntegrableOn (channelLower ch u) (Ioi 0) volume
  row : ch = .plus → ∀ᵐ r ∂halfLineMeasure,
    IntegrableOn (fun t => hartreeKernel r t * u t) (Ioi 0)

def channelTestAction (ch : HartreeChannel) (u φ : ℝ → ℝ) : ℝ :=
  -(∫ r, u r * deriv (deriv φ) r ∂halfLineMeasure) -
    ∫ r, channelLower ch u r * φ r ∂halfLineMeasure

private theorem tested_integrable (f φ : ℝ → ℝ)
    (hf : LocallyIntegrableOn f (Ioi 0) volume)
    (hc : Continuous φ) (hs : HasCompactSupport φ) (ht : tsupport φ ⊆ Ioi 0) :
    Integrable (fun r => f r * φ r) halfLineMeasure := by
  have hk : IsCompact (tsupport φ) := hs
  have hi := (hf.integrableOn_compact_subset ht hk).mul_continuousOn hc.continuousOn hk
  rw [← integrable_indicator_iff hk.measurableSet] at hi
  have hfull : Integrable (fun r => f r * φ r) volume := by
    refine hi.congr (Filter.Eventually.of_forall fun r => ?_)
    by_cases hr : r ∈ tsupport φ
    · rw [indicator_of_mem hr]
    · rw [indicator_of_notMem hr]
      change 0 = f r * φ r
      rw [image_eq_zero_of_notMem_tsupport hr,mul_zero]
  exact hfull.integrableOn

private theorem lower_add {ch : HartreeChannel} {u v : ℝ → ℝ}
    (hu : WeakBackground ch u) (hv : WeakBackground ch v) :
    channelLower ch (fun t => u t + v t) =ᵐ[halfLineMeasure]
      fun t => channelLower ch u t + channelLower ch v t := by
  cases ch with
  | minus =>
    filter_upwards with r
    unfold channelLower channelPoissonSource
    ring
  | plus =>
    filter_upwards [hu.row rfl, hv.row rfl] with r iu iv
    have hn : nonlocalApply (fun t => u t + v t) r = nonlocalApply u r + nonlocalApply v r := by
      unfold nonlocalApply
      simp only [mul_add]
      exact integral_add iu iv
    unfold channelLower channelPoissonSource
    rw [hn]
    ring

private theorem weak_add {ch : HartreeChannel} {u v : ℝ → ℝ}
    (hu : WeakBackground ch u) (hv : WeakBackground ch v) :
    WeakBackground ch (fun r => u r + v r) := by
  refine ⟨hu.profile.add hv.profile,?_,?_⟩
  · exact LocallyIntegrableOn.congr (lower_add hu hv).symm (hu.lower.add hv.lower)
  · intro hp
    filter_upwards [hu.row hp,hv.row hp] with r iu iv
    simp only [mul_add]
    exact iu.add iv

private theorem test_add {ch : HartreeChannel} {u v : ℝ → ℝ}
    (hu : WeakBackground ch u) (hv : WeakBackground ch v) (φ : ℝ → ℝ)
    (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (ht : tsupport φ ⊆ Ioi 0) :
    channelTestAction ch (fun t => u t + v t) φ =
      channelTestAction ch u φ + channelTestAction ch v φ := by
  have hd := (contDiff_infty_iff_deriv.mp (contDiff_infty_iff_deriv.mp hφ).2).2.continuous
  have hs : tsupport (deriv (deriv φ)) ⊆ Ioi (0:ℝ) :=
    tsupport_deriv_subset.trans (tsupport_deriv_subset.trans ht)
  have he := integral_congr_ae ((lower_add hu hv).mono fun r hr => congrArg (· * φ r) hr)
  unfold channelTestAction
  rw [he]
  simp only [add_mul]
  rw [integral_add (tested_integrable _ _ hu.profile hd hc.deriv.deriv hs)
      (tested_integrable _ _ hv.profile hd hc.deriv.deriv hs),
      integral_add (tested_integrable _ _ hu.lower hφ.continuous hc ht)
      (tested_integrable _ _ hv.lower hφ.continuous hc ht)]
  ring

private theorem hlower_source (ch : HartreeChannel) (h F : ℝ → ℝ) (r : ℝ) :
    channelPoissonSource ch h F r = F r + channelLower ch h r := by
  cases ch <;> unfold channelLower channelPoissonSource <;> ring

private theorem test_action_iff (ch : HartreeChannel) (h F : ℝ → ℝ)
    (hw : WeakBackground ch h) (hF : LocallyIntegrableOn F (Ioi 0) volume) :
    WeakChannelEquation ch h F ↔ ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      tsupport φ ⊆ Ioi 0 →
      channelTestAction ch h φ = ∫ r, F r * φ r ∂halfLineMeasure := by
  have hid (φ : ℝ → ℝ) (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (ht : tsupport φ ⊆ Ioi 0) :
      (∫ r, channelPoissonSource ch h F r * φ r ∂halfLineMeasure) =
        (∫ r, F r * φ r ∂halfLineMeasure) + ∫ r, channelLower ch h r * φ r ∂halfLineMeasure := by
    simp only [hlower_source, add_mul]
    exact integral_add (tested_integrable _ _ hF hφ.continuous hc ht)
      (tested_integrable _ _ hw.lower hφ.continuous hc ht)
  constructor
  · intro he φ hφ hc ht
    unfold channelTestAction
    have hh := he φ hφ hc ht
    rw [hid φ hφ hc ht] at hh
    linarith
  · intro he φ hφ hc ht
    rw [hid φ hφ hc ht]
    have hh := he φ hφ hc ht
    unfold channelTestAction at hh
    linarith

private theorem weak_of_dressed (ch : HartreeChannel) (u : ℝ → ℝ)
    (hc : ContinuousOn u (Ioi 0))
    (hw : MemLp (fun t => weightedGreenDecay t*u t) 2 halfLineMeasure) :
    WeakBackground ch u := by
  refine ⟨hc.locallyIntegrableOn measurableSet_Ioi,?_,?_⟩
  · have hl : ContinuousOn (channelLower ch u) (Ioi 0) := by
      cases ch with
      | minus => exact continuousOn_const.add (potential_continuous.continuousOn.mul hc)
      | plus =>
        exact (continuousOn_const.add ((continuous_const.mul potential_continuous).continuousOn.mul hc)).add
          (nonlocalApply_continuous_of_weighted_memLp u hw).continuousOn
    exact hl.locallyIntegrableOn measurableSet_Ioi
  · intro _
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with r hr
    exact nonlocalApply_integrable_of_weighted_memLp u hw (le_of_lt hr)

private theorem weighted_locally_integrable (s : ℝ) (hs : 3/2 < s)
    (f : ℝ → ℝ) (hf : InWeightedL2 s f) : LocallyIntegrableOn f (Ioi 0) volume :=
  (show IntegrableOn f (Ioi 0) volume from
    (physical_source_integrable_and_first_moment s hs f hf).1).locallyIntegrableOn

/-- Equality on all compactly supported smooth tests in the open half-line. -/
def TestEq (F G : (ℝ → ℝ) → ℝ) : Prop :=
  ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ioi 0 → F φ = G φ

theorem affine_test_iff (ch : HartreeChannel) (s R a : ℝ)
    (hs : 3/2 < s) (hs' : s < 2) (hR : 2 ≤ R) (q b h G : ℝ → ℝ)
    (F : (ℝ → ℝ) → ℝ) (hq : ContDiff ℝ ∞ q) (hfar : ∀ t > R, q t = t)
    (hB : WeakBackground ch b) (hz : ZeroSlopeDirichlet h)
    (hw : InWeightedL2 (-s) h) (hG : InWeightedL2 s G)
    (hres : TestEq F (fun φ => channelTestAction ch b φ + ∫ r, G r*φ r ∂halfLineMeasure)) :
    WeakChannelEquation ch h (fun t => G t-a*channelApply ch q t) ↔
      TestEq (channelTestAction ch (fun t => b t+a*q t+h t)) F := by
  let Q : ℝ → ℝ := fun t => a*q t
  have hQC : ContDiff ℝ ∞ Q := contDiff_const.mul hq
  have hQ1 : ContDiff ℝ 1 (deriv Q) := (contDiff_infty_iff_deriv.mp hQC).2.of_le (by simp)
  have hqLp := general_affine_conjugate_memLp q hq.continuous R hR hfar
  have hQLp : MemLp (fun t => weightedGreenDecay t*Q t) 2 halfLineMeasure := by
    have he : (fun t => weightedGreenDecay t*Q t) = fun t => a*(weightedGreenDecay t*q t) := by
      funext t
      unfold Q
      ring
    rw [he]
    exact hqLp.const_mul a
  have hQB := weak_of_dressed ch Q hQC.continuous.continuousOn hQLp
  have hHB := weak_of_dressed ch h hz.diff.continuousOn (dress_memLp s hs'.le h hw)
  have hGL := weighted_locally_integrable s hs G hG
  have hQL := weighted_locally_integrable s hs (channelApply ch q)
    (general_channel_source_weighted ch s R hs'.le hR q hq hfar)
  have haQL : LocallyIntegrableOn (fun t => a*channelApply ch q t) (Ioi 0) volume := hQL.smul a
  have hSO : ∀ᵐ r ∂halfLineMeasure, channelApply ch Q r = a*channelApply ch q r := by
    filter_upwards with r
    cases ch with
    | minus =>
      change hMinusApply (fun t => a*q t) r = a*hMinusApply q r
      unfold hMinusApply
      rw [deriv_const_mul_field',deriv_const_mul_field]
      ring
    | plus => exact HBL.V7.GlobalRealCorrection.hPlus_const_mul a q r
  have hQA : WeakChannelEquation ch Q (fun t => a*channelApply ch q t) :=
    actual_channel_weak_all_tests ch Q _ (hQC.differentiable (by simp)).differentiableOn
      (fun _ _ _ _ => hQ1.contDiffOn.absolutelyContinuousOnInterval) hSO
  have hQT := (test_action_iff ch Q _ hQB haQL).mp hQA
  rw [test_action_iff ch h (fun t => G t - a*channelApply ch q t) hHB (hGL.sub haQL)]
  have he (φ : ℝ → ℝ) (hd : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (ht : tsupport φ ⊆ Ioi 0) :
      channelTestAction ch (fun t => b t+a*q t+h t) φ =
        channelTestAction ch b φ + (∫ r, (a*channelApply ch q r)*φ r ∂halfLineMeasure) +
          channelTestAction ch h φ := by
    change channelTestAction ch (fun t => (b t+Q t)+h t) φ = _
    rw [test_add (weak_add hB hQB) hHB φ hd hc ht,test_add hB hQB φ hd hc ht,hQT φ hd hc ht]
  have hi (φ : ℝ → ℝ) (hd : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (ht : tsupport φ ⊆ Ioi 0) :
      (∫ r, (G r-a*channelApply ch q r)*φ r ∂halfLineMeasure) =
        (∫ r, G r*φ r ∂halfLineMeasure) - ∫ r, (a*channelApply ch q r)*φ r ∂halfLineMeasure := by
    simp only [sub_mul]
    exact integral_sub (tested_integrable _ _ hGL hd.continuous hc ht)
      (tested_integrable _ _ haQL hd.continuous hc ht)
  constructor
  · intro hh φ hd hc ht
    rw [he φ hd hc ht,hh φ hd hc ht,hi φ hd hc ht,hres φ hd hc ht]
    ring
  · intro hh φ hd hc ht
    have h := hh φ hd hc ht
    rw [he φ hd hc ht,hres φ hd hc ht] at h
    rw [hi φ hd hc ht]
    linarith

def CrossedTestEquation (q u v hp hm : ℝ → ℝ) (ep em : ℝ) (f₁ f₂ : (ℝ → ℝ) → ℝ) : Prop :=
  TestEq (channelTestAction .minus (fun t => v t+em*q t+hm t)) f₁ ∧
  TestEq (fun φ => -channelTestAction .plus (fun t => u t+ep*q t+hp t) φ) f₂

/-- Action of the full crossed Hamiltonian on distributions represented on
smooth test functions. The two residual functions are the only inputs
constrained by the weighted source norm. -/
theorem original21_crossed_distributions (s R : ℝ) (hs : 3/2 < s) (hs' : s < 2)
    (hR : 2 ≤ R) (q ζp ζm : ℝ → ℝ) (hq : ContDiff ℝ ∞ q)
    (hq0 : q 0 = 0) (hqD : deriv q 0 = 0) (hfar : ∀ t > R, q t = t)
    (hcp : Continuous ζp) (hsp : HasCompactSupport ζp)
    (hzp : (∫ r, ζp r*resonancePlus r ∂halfLineMeasure) ≠ 0)
    (hcm : Continuous ζm) (hsm : HasCompactSupport ζm)
    (hzm : (∫ r, ζm r*resonanceMinus r ∂halfLineMeasure) ≠ 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ (u v G₁ G₂ : ℝ → ℝ) (f₁ f₂ : (ℝ → ℝ) → ℝ),
      WeakBackground .plus u → WeakBackground .minus v →
      InWeightedL2 s G₁ → InWeightedL2 s G₂ →
      TestEq f₁ (fun φ => channelTestAction .minus v φ + ∫ r, G₁ r*φ r ∂halfLineMeasure) →
      TestEq f₂ (fun φ => -channelTestAction .plus u φ + ∫ r, G₂ r*φ r ∂halfLineMeasure) →
      let ep := channelPairing .plus G₂ / channelLimit .plus
      let em := -channelPairing .minus G₁ / channelLimit .minus
      ∃ hp hm : ℝ → ℝ, ZeroSlopeDirichlet hp ∧ ZeroSlopeDirichlet hm ∧
        InWeightedL2 (-s) hp ∧ InWeightedL2 (-s) hm ∧
        (∫ r, ζp r*hp r ∂halfLineMeasure) = 0 ∧
        (∫ r, ζm r*hm r ∂halfLineMeasure) = 0 ∧
        CrossedTestEquation q u v hp hm ep em f₁ f₂ ∧
        |ep| + |em| + pairNorm (-s) hp hm ≤ C * pairNorm s G₁ G₂ ∧
        (∀ kp km : ℝ → ℝ, ZeroSlopeDirichlet kp → ZeroSlopeDirichlet km →
          InWeightedL2 (-s) kp → InWeightedL2 (-s) km →
          (∫ r, ζp r*kp r ∂halfLineMeasure) = 0 →
          (∫ r, ζm r*km r ∂halfLineMeasure) = 0 →
          CrossedTestEquation q u v kp km ep em f₁ f₂ →
          (hp =ᵐ[halfLineMeasure] kp) ∧ (hm =ᵐ[halfLineMeasure] km)) := by
  obtain ⟨C,hC,hsolve⟩ := original21_crossed_normalization s R hs hs' hR q ζp ζm
    hq hq0 hqD hfar hcp hsp hzp hcm hsm hzm
  refine ⟨C,hC,?_⟩
  intro u v G₁ G₂ f₁ f₂ hu hv h₁ h₂ hf₁ hf₂
  let ep := channelPairing .plus G₂ / channelLimit .plus
  let em := -channelPairing .minus G₁ / channelLimit .minus
  have hneg : InWeightedL2 s (fun r => -G₂ r) := by
    unfold InWeightedL2 at h₂ ⊢
    have he : (fun r => affineJapaneseWeight s r * -G₂ r) =
        -(fun r => affineJapaneseWeight s r * G₂ r) := by
      funext r
      simp only [Pi.neg_apply, mul_neg]
    rw [he]
    exact h₂.neg
  have hfneg : TestEq (fun φ => -f₂ φ)
      (fun φ => channelTestAction .plus u φ + ∫ r, (-G₂ r)*φ r ∂halfLineMeasure) := by
    intro φ hd hc ht
    simp only [neg_mul, integral_neg]
    rw [hf₂ φ hd hc ht]
    ring
  have hbic (p m : ℝ → ℝ) (bp : ZeroSlopeDirichlet p) (bm : ZeroSlopeDirichlet m)
      (wp : InWeightedL2 (-s) p) (wm : InWeightedL2 (-s) m) :
      (WeakChannelEquation .minus m (fun t => G₁ t-em*hMinusApply q t) ∧
       WeakChannelEquation .plus p (fun t => -G₂ t-ep*hPlusApply q t)) ↔
        CrossedTestEquation q u v p m ep em f₁ f₂ := by
    have hm := affine_test_iff .minus s R em hs hs' hR q v m G₁ f₁ hq hfar hv bm wm h₁ hf₁
    have hp := affine_test_iff .plus s R ep hs hs' hR q u p (fun t => -G₂ t)
      (fun φ => -f₂ φ) hq hfar hu bp wp hneg hfneg
    constructor
    · rintro ⟨em',ep'⟩
      refine ⟨hm.mp em',?_⟩
      intro φ hd hc ht
      have he := hp.mp ep' φ hd hc ht
      change channelTestAction .plus (fun t => u t+ep*q t+p t) φ = -f₂ φ at he
      change -channelTestAction .plus (fun t => u t+ep*q t+p t) φ = f₂ φ
      linarith
    · rintro ⟨em',ep'⟩
      refine ⟨hm.mpr em',hp.mpr ?_⟩
      intro φ hd hc ht
      have he := ep' φ hd hc ht
      change -channelTestAction .plus (fun t => u t+ep*q t+p t) φ = f₂ φ at he
      change channelTestAction .plus (fun t => u t+ep*q t+p t) φ = -f₂ φ
      linarith
  obtain ⟨hp,hm,bp,bm,wp,wm,np,nm,em',ep',hest,huniq⟩ := hsolve G₁ G₂ h₁ h₂
  refine ⟨hp,hm,bp,bm,wp,wm,np,nm,(hbic hp hm bp bm wp wm).mp ⟨em',ep'⟩,hest,?_⟩
  intro kp km bkp bkm wkp wkm nkp nkm hkE
  have he := (hbic kp km bkp bkm wkp wkm).mpr hkE
  exact huniq kp km bkp bkm wkp wkm nkp nkm he.1 he.2

#print axioms affine_test_iff
#print axioms original21_crossed_distributions
/-- The two-channel norm in the estimate is exactly the integral norm
of the Euclidean vector of the two physical residuals. -/
theorem pairNorm_integral (s : ℝ) (f g : ℝ → ℝ)
    (hf : InWeightedL2 s f) (hg : InWeightedL2 s g) :
    pairNorm s f g = Real.sqrt (∫ r, affineJapaneseWeight s r ^ 2 *
      (f r ^ 2 + g r ^ 2) ∂halfLineMeasure) := by
  have scalar (u : ℝ → ℝ) (hu : InWeightedL2 s u) :
      wNorm s u ^ 2 = ∫ r, (affineJapaneseWeight s r * u r)^2 ∂halfLineMeasure := by
    have he : wNorm s u = ‖weightedSourceDataL2 s u hu‖ := (Lp.norm_toLp _ hu).symm
    rw [he, ← real_inner_self_eq_norm_sq, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [weightedSourceDataL2_ae s u hu] with r hr
    rw [hr, Real.inner_apply, pow_two]
  unfold pairNorm
  rw [scalar f hf, scalar g hg, ← integral_add hf.integrable_sq hg.integrable_sq]
  apply congrArg Real.sqrt
  apply integral_congr_ae
  filter_upwards with r
  ring

#print axioms pairNorm_integral

end HBL.V7.Item21
