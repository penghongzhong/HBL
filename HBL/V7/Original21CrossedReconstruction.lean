import HBL.V7.Original21CrossedNormalization
import HBL.V7.GlobalRealCorrectionScaling
import HBL.MonopoleProfileEquation

noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff
namespace HBL.V7.Item21
open HBL.Modulation.AffineTail HBL.Modulation.Monopole HBL.L2Kernel HBL.V7.Item19
open HBL.V7.GlobalRealCorrection

/-- Domain of the positive-radius, almost-everywhere differential expression.
Only the plus row contains the Hartree integral. No decay, boundary condition
or weight is imposed on the background. -/
structure ChannelDomain (ch : HartreeChannel) (u : ℝ → ℝ) : Prop where
  diff : DifferentiableOn ℝ u (Ioi 0)
  diffDeriv : ∀ᵐ r ∂halfLineMeasure, DifferentiableAt ℝ (deriv u) r
  row : ch = .plus → ∀ᵐ r ∂halfLineMeasure,
    IntegrableOn (fun t => hartreeKernel r t * u t) (Ioi 0)

private theorem deriv_add_on_positive {u v : ℝ → ℝ}
    (hu : DifferentiableOn ℝ u (Ioi 0)) (hv : DifferentiableOn ℝ v (Ioi 0))
    {r : ℝ} (hr : 0 < r) :
    deriv (fun t => u t + v t) =ᶠ[𝓝 r] fun t => deriv u t + deriv v t := by
  filter_upwards [Ioi_mem_nhds hr] with t ht
  exact (((hu t ht).differentiableAt (Ioi_mem_nhds ht)).hasDerivAt.add
    ((hv t ht).differentiableAt (Ioi_mem_nhds ht)).hasDerivAt).deriv

private theorem domain_add {ch : HartreeChannel} {u v : ℝ → ℝ}
    (hu : ChannelDomain ch u) (hv : ChannelDomain ch v) :
    ChannelDomain ch (fun t => u t+v t) := by
  refine ⟨hu.diff.add hv.diff,?_,?_⟩
  · filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi,hu.diffDeriv,
      hv.diffDeriv] with r hr hx hy
    exact ((hx.hasDerivAt.add hy.hasDerivAt).congr_of_eventuallyEq
      (deriv_add_on_positive hu.diff hv.diff hr)).differentiableAt
  · intro hp
    filter_upwards [hu.row hp,hv.row hp] with r hx hy
    simp only [mul_add]
    exact hx.add hy

private theorem channel_add_ae {ch : HartreeChannel} {u v : ℝ → ℝ}
    (hu : ChannelDomain ch u) (hv : ChannelDomain ch v) :
    ∀ᵐ r ∂halfLineMeasure, channelApply ch (fun t => u t+v t) r =
      channelApply ch u r + channelApply ch v r := by
  cases ch with
  | minus =>
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi,
      hu.diffDeriv,hv.diffDeriv] with r hr hx hy
    have hdd := (deriv_add_on_positive hu.diff hv.diff hr).deriv_eq.trans
      (hx.hasDerivAt.add hy.hasDerivAt).deriv
    change hMinusApply (fun t => u t+v t) r = hMinusApply u r + hMinusApply v r
    unfold hMinusApply
    rw [hdd]
    ring
  | plus =>
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi,hu.diffDeriv,
      hv.diffDeriv,hu.row rfl,hv.row rfl] with r hr hx hy iu iv
    exact hPlus_add u v r hr hu.diff hx hv.diff hy iu iv

private theorem channel_const_mul (ch : HartreeChannel) (a : ℝ) (q : ℝ → ℝ) (r : ℝ) :
    channelApply ch (fun t => a*q t) r = a * channelApply ch q r := by
  cases ch with
  | minus =>
    change hMinusApply (fun t => a*q t) r = a*hMinusApply q r
    unfold hMinusApply
    rw [deriv_const_mul_field',deriv_const_mul_field]
    ring
  | plus => exact hPlus_const_mul a q r

private theorem zeroSlope_domain (ch : HartreeChannel) (s : ℝ) (hs : s ≤ 2)
    (h : ℝ → ℝ) (hb : ZeroSlopeDirichlet h) (hw : InWeightedL2 (-s) h) :
    ChannelDomain ch h := by
  refine ⟨hb.diff,?_,?_⟩
  · have hall : ∀ᵐ r ∂(volume : Measure ℝ), ∀ (a b : ℚ), 0 < (a : ℝ) →
        (a : ℝ) ≤ b → r ∈ uIcc (a : ℝ) (b : ℝ) → DifferentiableAt ℝ (deriv h) r := by
      apply ae_all_iff.2
      intro a
      apply ae_all_iff.2
      intro b
      by_cases ha : 0 < (a : ℝ)
      · by_cases hab : (a : ℝ) ≤ b
        · filter_upwards [(hb.derivAC a b ha hab).ae_differentiableAt] with r hr
          exact fun _ _ => hr
        · exact Filter.Eventually.of_forall fun _ _ h => (hab h).elim
      · exact Filter.Eventually.of_forall fun _ h => (ha h).elim
    apply (ae_restrict_iff' measurableSet_Ioi).2
    filter_upwards [hall] with r hr
    intro hr0
    obtain ⟨a,ha,har⟩ := exists_rat_btwn (show 0 < r from hr0)
    obtain ⟨b,hrb⟩ := exists_rat_gt r
    exact hr a b ha (har.trans hrb).le (Icc_subset_uIcc ⟨har.le,hrb.le⟩)
  · intro _
    have hLp : MemLp (fun r => weightedGreenDecay r * h r) 2 halfLineMeasure :=
      dress_memLp s hs h hw
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with r hr
    exact nonlocalApply_integrable_of_weighted_memLp h hLp (le_of_lt hr)

private theorem affine_domain (ch : HartreeChannel) (a R : ℝ) (hR : 2 ≤ R)
    (q : ℝ → ℝ) (hq : ContDiff ℝ ∞ q) (hfar : ∀ t > R, q t = t) :
    ChannelDomain ch (fun t => a*q t) := by
  have hC : ContDiff ℝ 2 (fun t => a*q t) := contDiff_const.mul (hq.of_le (by simp))
  refine ⟨(hC.differentiable (by norm_num)).differentiableOn,
    Filter.Eventually.of_forall ((hC.deriv' (n := 1)).differentiable (by norm_num)),?_⟩
  intro _
  have hQ := general_affine_conjugate_memLp q hq.continuous R hR hfar
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with r hr
  have he : (fun t => hartreeKernel r t*(a*q t)) = fun t => a*(hartreeKernel r t*q t) := by
    funext t
    ring
  rw [he]
  exact (nonlocalApply_integrable_of_weighted_memLp q hQ (le_of_lt hr)).const_mul a

private theorem affine_superposition (ch : HartreeChannel) (s R a : ℝ)
    (hs : s ≤ 2) (hR : 2 ≤ R) (b q h : ℝ → ℝ)
    (hb : ChannelDomain ch b) (hq : ContDiff ℝ ∞ q) (hfar : ∀ r > R, q r = r)
    (hz : ZeroSlopeDirichlet h) (hw : InWeightedL2 (-s) h) :
    ∀ᵐ r ∂halfLineMeasure, channelApply ch (fun t => b t+a*q t+h t) r =
      channelApply ch b r + a*channelApply ch q r + channelApply ch h r := by
  have hA := affine_domain ch a R hR q hq hfar
  have hH := zeroSlope_domain ch s hs h hz hw
  filter_upwards [channel_add_ae (domain_add hb hA) hH,channel_add_ae hb hA] with r h1 h2
  rw [h2,channel_const_mul] at h1
  exact h1

/-- Subtracting a background from the full crossed equation is reversible on
the domain of the actual half-line differential and Hartree expressions. -/
theorem crossed_reconstruction_iff (s R ep em : ℝ) (hs : 3/2 < s) (hs' : s < 2)
    (hR : 2 ≤ R) (q u v hp hm f₁ f₂ : ℝ → ℝ)
    (hq : ContDiff ℝ ∞ q) (hfar : ∀ t > R, q t = t)
    (hu : ChannelDomain .plus u) (hv : ChannelDomain .minus v)
    (hbp : ZeroSlopeDirichlet hp) (hbm : ZeroSlopeDirichlet hm)
    (hwp : InWeightedL2 (-s) hp) (hwm : InWeightedL2 (-s) hm)
    (hFm : InWeightedL2 s (fun r => f₁ r - hMinusApply v r - em*hMinusApply q r))
    (hFp : InWeightedL2 s (fun r => -(f₂ r + hPlusApply u r) - ep*hPlusApply q r)) :
    (WeakChannelEquation .minus hm (fun r => f₁ r - hMinusApply v r - em*hMinusApply q r) ∧
     WeakChannelEquation .plus hp (fun r => -(f₂ r + hPlusApply u r) - ep*hPlusApply q r)) ↔
    ((∀ᵐ r ∂halfLineMeasure, hMinusApply (fun t => v t+em*q t+hm t) r = f₁ r) ∧
     (∀ᵐ r ∂halfLineMeasure, -hPlusApply (fun t => u t+ep*q t+hp t) r = f₂ r)) := by
  rw [← actual_weighted_weak_iff .minus s hs hs'.le hm _ hwm hFm hbm,
      ← actual_weighted_weak_iff .plus s hs hs'.le hp _ hwp hFp hbp]
  have hmS := affine_superposition .minus s R em hs'.le hR v q hm hv hq hfar hbm hwm
  have hpS := affine_superposition .plus s R ep hs'.le hR u q hp hu hq hfar hbp hwp
  change (∀ᵐ r ∂halfLineMeasure, hMinusApply (fun t => v t+em*q t+hm t) r =
    hMinusApply v r + em*hMinusApply q r + hMinusApply hm r) at hmS
  change (∀ᵐ r ∂halfLineMeasure, hPlusApply (fun t => u t+ep*q t+hp t) r =
    hPlusApply u r + ep*hPlusApply q r + hPlusApply hp r) at hpS
  constructor
  · rintro ⟨hmE,hpE⟩
    constructor
    · filter_upwards [hmS,hmE] with r hsum he
      change hMinusApply hm r = f₁ r - hMinusApply v r - em*hMinusApply q r at he
      linarith
    · filter_upwards [hpS,hpE] with r hsum he
      change hPlusApply hp r = -(f₂ r + hPlusApply u r) - ep*hPlusApply q r at he
      linarith
  · rintro ⟨hmE,hpE⟩
    constructor
    · filter_upwards [hmS,hmE] with r hsum he
      change hMinusApply hm r = f₁ r - hMinusApply v r - em*hMinusApply q r
      linarith
    · filter_upwards [hpS,hpE] with r hsum he
      change hPlusApply hp r = -(f₂ r + hPlusApply u r) - ep*hPlusApply q r
      linarith

#print axioms crossed_reconstruction_iff

/-- The full two rows of the reconstructed crossed operator, including both
backgrounds. -/
def CrossedEquation (q u v hp hm f₁ f₂ : ℝ → ℝ) (ep em : ℝ) : Prop :=
  (∀ᵐ r ∂halfLineMeasure, hMinusApply (fun t => v t+em*q t+hm t) r = f₁ r) ∧
  (∀ᵐ r ∂halfLineMeasure, -hPlusApply (fun t => u t+ep*q t+hp t) r = f₂ r)

/-- Existence, uniqueness and a uniform estimate for the full two-component
operator on arbitrary admissible backgrounds. -/
theorem original21_crossed_operator (s R : ℝ) (hs : 3/2 < s) (hs' : s < 2)
    (hR : 2 ≤ R) (q ζp ζm : ℝ → ℝ) (hq : ContDiff ℝ ∞ q)
    (hq0 : q 0 = 0) (hqD : deriv q 0 = 0) (hfar : ∀ t > R, q t = t)
    (hcp : Continuous ζp) (hsp : HasCompactSupport ζp)
    (hzp : (∫ r, ζp r*resonancePlus r ∂halfLineMeasure) ≠ 0)
    (hcm : Continuous ζm) (hsm : HasCompactSupport ζm)
    (hzm : (∫ r, ζm r*resonanceMinus r ∂halfLineMeasure) ≠ 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ u v f₁ f₂ : ℝ → ℝ,
      ChannelDomain .plus u → ChannelDomain .minus v →
      let G₁ := fun r => f₁ r - hMinusApply v r
      let G₂ := fun r => f₂ r + hPlusApply u r
      InWeightedL2 s G₁ → InWeightedL2 s G₂ →
      let ep := channelPairing .plus G₂ / channelLimit .plus
      let em := -channelPairing .minus G₁ / channelLimit .minus
      ∃ hp hm : ℝ → ℝ, ZeroSlopeDirichlet hp ∧ ZeroSlopeDirichlet hm ∧
        InWeightedL2 (-s) hp ∧ InWeightedL2 (-s) hm ∧
        (∫ r, ζp r*hp r ∂halfLineMeasure) = 0 ∧
        (∫ r, ζm r*hm r ∂halfLineMeasure) = 0 ∧
        CrossedEquation q u v hp hm f₁ f₂ ep em ∧
        |ep| + |em| + pairNorm (-s) hp hm ≤ C * pairNorm s G₁ G₂ ∧
        (∀ kp km : ℝ → ℝ, ZeroSlopeDirichlet kp → ZeroSlopeDirichlet km →
          InWeightedL2 (-s) kp → InWeightedL2 (-s) km →
          (∫ r, ζp r*kp r ∂halfLineMeasure) = 0 →
          (∫ r, ζm r*km r ∂halfLineMeasure) = 0 →
          CrossedEquation q u v kp km f₁ f₂ ep em →
          (hp =ᵐ[halfLineMeasure] kp) ∧ (hm =ᵐ[halfLineMeasure] km)) := by
  obtain ⟨C,hC,hsolve⟩ := original21_crossed_normalization s R hs hs' hR q ζp ζm
    hq hq0 hqD hfar hcp hsp hzp hcm hsm hzm
  refine ⟨C,hC,?_⟩
  intro u v f₁ f₂ hu hv
  dsimp only
  intro hG₁ hG₂
  let G₁ := fun r => f₁ r - hMinusApply v r
  let G₂ := fun r => f₂ r + hPlusApply u r
  let ep := channelPairing .plus G₂ / channelLimit .plus
  let em := -channelPairing .minus G₁ / channelLimit .minus
  have hneg : InWeightedL2 s (fun r => -G₂ r) := by
    change InWeightedL2 s G₂ at hG₂
    unfold InWeightedL2 at hG₂ ⊢
    have he : (fun r => affineJapaneseWeight s r * -G₂ r) =
        -(fun r => affineJapaneseWeight s r * G₂ r) := by
      funext r
      simp only [Pi.neg_apply, mul_neg]
    rw [he]
    exact hG₂.neg
  have wm := (general_affine_corrected_source .minus s R (by linarith) hs'.le hR
    q G₁ hq hq0 hqD hfar hG₁ em).1
  have wp := (general_affine_corrected_source .plus s R (by linarith) hs'.le hR
    q (fun r => -G₂ r) hq hq0 hqD hfar hneg ep).1
  obtain ⟨hp,hm,bp,bm,whp,whm,np,nm,hmE,hpE,hest,huniq⟩ := hsolve G₁ G₂ hG₁ hG₂
  have bridge := crossed_reconstruction_iff s R ep em hs hs' hR q u v hp hm f₁ f₂
    hq hfar hu hv bp bm whp whm wm wp
  refine ⟨hp,hm,bp,bm,whp,whm,np,nm,bridge.mp ⟨hmE,hpE⟩,hest,?_⟩
  intro kp km bkp bkm wkp wkm nkp nkm hkE
  have hke := (crossed_reconstruction_iff s R ep em hs hs' hR q u v kp km f₁ f₂
    hq hfar hu hv bkp bkm wkp wkm wm wp).mpr hkE
  exact huniq kp km bkp bkm wkp wkm nkp nkm hke.1 hke.2

#print axioms original21_crossed_operator

/-- Both corrected residuals are orthogonal to their physical resonances
exactly for the two displayed coefficients of the background residual. -/
theorem crossed_resonance_coordinates
    (s R : ℝ) (hs : 3/2 < s) (hs' : s < 2) (hR : 2 ≤ R)
    (q G₁ G₂ : ℝ → ℝ) (hq : ContDiff ℝ ∞ q)
    (h0 : q 0 = 0) (hD : deriv q 0 = 0) (hfar : ∀ r > R, q r = r)
    (h₁ : InWeightedL2 s G₁) (h₂ : InWeightedL2 s G₂) (em ep : ℝ) :
    (channelPairing .minus (fun r => G₁ r - em * hMinusApply q r) = 0 ∧
      channelPairing .plus (fun r => G₂ r + ep * hPlusApply q r) = 0) ↔
    (em = -channelPairing .minus G₁ / channelLimit .minus ∧
      ep = channelPairing .plus G₂ / channelLimit .plus) := by
  have hneg (g : ℝ → ℝ) :
      channelPairing .plus (fun r => -g r) = -channelPairing .plus g := by
    unfold channelPairing
    simp only [mul_neg, integral_neg]
  have hw : InWeightedL2 s (fun r => -G₂ r) := by
    unfold InWeightedL2 at h₂ ⊢
    have he : (fun r => affineJapaneseWeight s r * -G₂ r) =
        -(fun r => affineJapaneseWeight s r * G₂ r) := by
      funext r
      simp only [Pi.neg_apply, mul_neg]
    rw [he]
    exact h₂.neg
  have hm := (general_affine_corrected_source .minus s R (by linarith) hs'.le hR
      q G₁ hq h0 hD hfar h₁ em).2
  have hp := (general_affine_corrected_source .plus s R (by linarith) hs'.le hR
      q (fun r => -G₂ r) hq h0 hD hfar hw ep).2
  have he : (fun r => -G₂ r - ep * channelApply .plus q r) =
      (fun r => -(G₂ r + ep * hPlusApply q r)) := by
    funext r
    change -G₂ r - ep * hPlusApply q r = _
    ring
  rw [he, hneg, hneg, neg_neg, neg_eq_zero] at hp
  exact and_congr hm hp

#print axioms crossed_resonance_coordinates

end HBL.V7.Item21
