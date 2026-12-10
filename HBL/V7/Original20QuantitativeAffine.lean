import HBL.V7.DotItem19.Original19GeneralCutoffWeak
import HBL.FredholmCokernelAlternative
import HBL.V7.DotItem19.Item19ExactWeightedGreen

noncomputable section
set_option autoImplicit false
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace
namespace HBL.V7.Item20
open HBL.Modulation.AffineTail HBL.Modulation.Monopole HBL.L2Kernel
open HBL.V7.Item19 HBL.V7.DirichletWeakSecondDerivative HBL.Fredholm

private abbrev E := RealL2 halfLineMeasure

/-- The actual weighted Lebesgue L2 norm on the positive half-line. -/
def wNorm (s : ℝ) (f : ℝ → ℝ) : ℝ :=
  (eLpNorm (fun r => affineJapaneseWeight s r*f r) 2 halfLineMeasure).toReal

private theorem wNorm_eq (s : ℝ) (f : ℝ → ℝ) (hf : InWeightedL2 s f) :
    wNorm s f = ‖weightedSourceDataL2 s f hf‖ := by
  exact (Lp.norm_toLp _ hf).symm

private theorem wNorm_nonneg (s : ℝ) (f : ℝ → ℝ) : 0 ≤ wNorm s f :=
  ENNReal.toReal_nonneg

private theorem wNorm_congr (s : ℝ) {f g : ℝ → ℝ}
    (he : f =ᵐ[halfLineMeasure] g) : wNorm s f = wNorm s g := by
  unfold wNorm
  rw [eLpNorm_congr_ae (he.mono fun r hr => congrArg (affineJapaneseWeight s r * ·) hr)]

private theorem wNorm_add (s : ℝ) (f g : ℝ → ℝ)
    (hf : InWeightedL2 s f) (hg : InWeightedL2 s g) :
    wNorm s (fun r => f r+g r) ≤ wNorm s f+wNorm s g := by
  have hw : InWeightedL2 s (fun r => f r+g r) := by
    unfold InWeightedL2 at hf hg ⊢
    have he : (fun r => affineJapaneseWeight s r * (f r + g r)) =
        (fun r => affineJapaneseWeight s r * f r) + (fun r => affineJapaneseWeight s r * g r) := by
      funext r
      simp only [Pi.add_apply, mul_add]
    rw [he]
    exact hf.add hg
  rw [wNorm_eq s _ hw,wNorm_eq s f hf,wNorm_eq s g hg]
  have he : weightedSourceDataL2 s _ hw =
      weightedSourceDataL2 s f hf+weightedSourceDataL2 s g hg := by
    apply Lp.ext
    filter_upwards [weightedSourceDataL2_ae s _ hw,weightedSourceDataL2_ae s f hf,
      weightedSourceDataL2_ae s g hg,Lp.coeFn_add (weightedSourceDataL2 s f hf)
        (weightedSourceDataL2 s g hg)] with r hr hf' hg' hsum
    rw [hr,hsum,Pi.add_apply,hf',hg',mul_add]
  rw [he]
  exact norm_add_le _ _

private theorem wNorm_smul (s : ℝ) (f : ℝ → ℝ)
    (hf : InWeightedL2 s f) (a : ℝ) :
    wNorm s (fun r => a*f r) = |a| * wNorm s f := by
  have hw : InWeightedL2 s (fun r => a*f r) := by
    unfold InWeightedL2 at hf ⊢
    have he : (fun r => affineJapaneseWeight s r*(a*f r)) =
        (fun r => a*(affineJapaneseWeight s r*f r)) := by
      funext r
      ring
    rw [he]
    exact hf.const_mul a
  rw [wNorm_eq s _ hw,wNorm_eq s f hf]
  have he : weightedSourceDataL2 s _ hw = a • weightedSourceDataL2 s f hf := by
    apply Lp.ext
    filter_upwards [weightedSourceDataL2_ae s _ hw,weightedSourceDataL2_ae s f hf,
      Lp.coeFn_smul a (weightedSourceDataL2 s f hf)] with r hr hf' hsm
    rw [hr,hsm,Pi.smul_apply,hf',smul_eq_mul]
    ring
  rw [he,norm_smul,Real.norm_eq_abs]

private theorem weighted_undress_norm (s : ℝ) (hs : s ≤ 2) (x : E) :
    wNorm s (undress x) ≤ ‖x‖ := by
  let hx := undress_weighted x s hs
  rw [wNorm_eq s _ hx]
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [weightedSourceDataL2_ae s (undress x) hx] with r hr
  rw [hr]
  have hp : 0 < 1+r^2 := by positivity
  have hw : 0 ≤ affineJapaneseWeight s r := by unfold affineJapaneseWeight; positivity
  have hle := affineJapaneseWeight_le_one_add_sq s r hs
  unfold undress
  rw [← mul_assoc,norm_mul,Real.norm_of_nonneg (mul_nonneg hw (inv_nonneg.mpr hp.le))]
  apply mul_le_of_le_one_left (norm_nonneg _)
  rwa [← div_eq_mul_inv,div_le_one hp]

/-- Uniform bound on the genuinely normalized Fredholm inverse, derived
from compactness and the exact one-dimensional kernel. -/
private theorem normalized_hilbert_bound
    (K : E →L[ℝ] E) (hK : IsCompactOperator K) (z ψ : E)
    (hz : inner ℝ z ψ ≠ 0)
    (hker : ∀ x : E, (1-K) x = 0 → ∃ a : ℝ, x = a • ψ) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : E, inner ℝ z x = 0 →
      ‖x‖ ≤ C*‖(1-K) x‖ := by
  let A : E →L[ℝ] E := 1-K
  obtain ⟨c,hc⟩ := one_sub_antilipschitz_on_kernelComplement hK
  let D : ℝ := 1+‖z‖*‖ψ‖/ |inner ℝ z ψ|
  have hD : 0 < D := by unfold D; positivity
  refine ⟨D*((c:ℝ)+1),by positivity,?_⟩
  intro x hx
  have hm : A x ∈ (kernelComplementRestriction A).range := by
    rw [range_kernelComplementRestriction]
    exact ⟨x,rfl⟩
  obtain ⟨u,hu⟩ := hm
  have hu' : A (u:E) = A x := hu
  have huB : ‖(u:E)‖ ≤ (c:ℝ)*‖A x‖ := by
    have hh := (antilipschitzWith_iff_le_mul_dist.mp hc) u 0
    rw [dist_zero_right, map_zero, dist_zero_right] at hh
    change ‖(u:E)‖ ≤ (c:ℝ) * ‖A (u:E)‖ at hh
    rwa [hu'] at hh
  have hd : A (x-(u:E)) = 0 := by rw [map_sub,hu',sub_self]
  obtain ⟨a,ha⟩ := hker _ hd
  have hxa : x = (u:E)+a • ψ := by
    have hh := sub_eq_iff_eq_add.mp ha
    exact hh.trans (add_comm _ _)
  have hcoef := congrArg (innerSL ℝ z).toLinearMap ha
  change (innerSL ℝ z).toLinearMap (x-(u:E)) =
    (innerSL ℝ z).toLinearMap (a • ψ) at hcoef
  rw [map_sub,map_smul] at hcoef
  change inner ℝ z x-inner ℝ z (u:E) = a*inner ℝ z ψ at hcoef
  rw [hx,zero_sub] at hcoef
  have hAbs : |a| * |inner ℝ z ψ| ≤ ‖z‖*‖(u:E)‖ := by
    rw [← abs_mul,← hcoef,abs_neg]
    exact abs_real_inner_le_norm _ _
  have haB := (le_div_iff₀ (abs_pos.mpr hz)).2 hAbs
  have hxB : ‖x‖ ≤ D*‖(u:E)‖ := by
    calc
      ‖x‖ ≤ ‖(u:E)‖+ |a| * ‖ψ‖ := by
        rw [hxa]
        simpa only [norm_smul, Real.norm_eq_abs] using norm_add_le (u : E) (a • ψ)
      _ ≤ ‖(u:E)‖+(‖z‖*‖(u:E)‖/ |inner ℝ z ψ|)*‖ψ‖ :=
        add_le_add (le_refl _) (mul_le_mul_of_nonneg_right haB (norm_nonneg _))
      _ = D*‖(u:E)‖ := by unfold D; ring
  calc
    ‖x‖ ≤ D*((c:ℝ)*‖A x‖) := hxB.trans (mul_le_mul_of_nonneg_left huB hD.le)
    _ ≤ D*((c:ℝ)+1)*‖(1-K) x‖ := by
      change D*((c:ℝ)*‖A x‖) ≤ D*((c:ℝ)+1)*‖A x‖
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (by linarith)
        (norm_nonneg _)) hD.le

private def channelK (ch : HartreeChannel) : E →L[ℝ] E :=
  match ch with
  | .minus => weightedPhaseBirman
  | .plus => weightedBirmanSchwingerOperator

private def channelV (ch : HartreeChannel) : E →L[ℝ] E :=
  match ch with
  | .minus => (3:ℝ) • ContinuousLinearMap.id ℝ E
  | .plus => weightedPotentialOperator

private def channelPsi (ch : HartreeChannel) : E :=
  match ch with
  | .minus => weightedPhaseResonanceL2
  | .plus => weightedScaleResonanceL2

private theorem channelPsi_ae (ch : HartreeChannel) :
    (channelPsi ch : ℝ → ℝ) =ᵐ[halfLineMeasure] dress (channelResonance ch) := by
  cases ch
  · exact weightedPhaseResonanceL2_ae.trans (Eventually.of_forall fun r => by
      unfold weightedPhaseResonance dress channelResonance
      rw [affineJapaneseDecay_two,mul_comm])
  · exact weightedScaleResonanceL2_ae.trans (Eventually.of_forall weightedScaleResonance_closed)

private theorem channelK_compact (ch : HartreeChannel) : IsCompactOperator (channelK ch) := by
  cases ch
  · exact weightedPhaseBirman_compact
  · exact weightedBirmanSchwingerOperator_compact

private theorem channelK_kernel (ch : HartreeChannel) (x : E)
    (hx : (1-channelK ch) x = 0) : ∃ a : ℝ, x = a • channelPsi ch := by
  cases ch
  · have hm : x ∈ (1-weightedPhaseBirman).ker := hx
    rw [weightedPhaseFredholm_kernel_eq_sine_span] at hm
    obtain ⟨a,ha⟩ := Submodule.mem_span_singleton.mp hm
    refine ⟨2*a,?_⟩
    unfold channelPsi weightedPhaseResonanceL2
    rw [smul_smul,show 2*a*(1/2:ℝ)=a by ring]
    exact ha.symm
  · change x-weightedBirmanSchwingerOperator x = 0 at hx
    obtain ⟨a,ha⟩ := Submodule.mem_span_singleton.mp
      (weightedBirmanSchwinger_fixed_mem_span x (sub_eq_zero.mp hx).symm)
    exact ⟨a,ha.symm⟩

private theorem channel_source_representative (ch : HartreeChannel)
    (h F : ℝ → ℝ) (x : E) (hx : (x:ℝ → ℝ) =ᵐ[halfLineMeasure] dress h) :
    channelPoissonSource ch h F =ᵐ[halfLineMeasure]
      (fun r => undress (channelV ch x) r+F r) := by
  cases ch
  · filter_upwards [actual_minus_undress x h hx] with r hr
    change F r+potential r*h r = undress ((3:ℝ) • x) r+F r
    rw [hr,add_comm]
  · filter_upwards [actual_plus_undress x h hx] with r hr
    rw [physicalHartree_eq_nonlocalApply] at hr
    change F r+3*potential r*h r+nonlocalApply h r =
      undress (weightedPotentialOperator x) r+F r
    rw [hr,potential]
    ring

private theorem exact_green_norm (s : ℝ) (hs : 3/2 < s)
    (g h : ℝ → ℝ) (hg : InWeightedL2 s g) (hh : InWeightedL2 (-s) h)
    (he : h =ᵐ[halfLineMeasure] physicalGreen g) :
    wNorm (-s) h ≤ ‖exactWeightedGreenOperator s (by linarith)‖*wNorm s g := by
  let x := weightedSourceDataL2 s g hg
  let T := exactWeightedGreenOperator s (by linarith : 1<s)
  have hT : (T x : ℝ → ℝ) =ᵐ[halfLineMeasure]
      (fun r => affineJapaneseWeight (-s) r*h r) := by
    unfold T exactWeightedGreenOperator exactWeightedGreenKernelL2
    refine (operator_toLp_ae_eq_integral _ _ x).trans ?_
    filter_upwards [he] with r hr
    rw [hr,physicalGreen,← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [weightedSourceDataL2_ae s g hg] with t ht
    rw [ht]
    change min r t * affineJapaneseDecay s r * affineJapaneseDecay s t *
      (affineJapaneseWeight s t*g t) =
      affineJapaneseWeight (-s) r*(min r t*g t)
    have hW : affineJapaneseWeight (-s) r = affineJapaneseDecay s r := rfl
    rw [hW]
    calc
      _ = (affineJapaneseDecay s t*affineJapaneseWeight s t)*
        (affineJapaneseDecay s r*(min r t*g t)) := by ring
      _ = _ := by rw [affineJapaneseDecay_mul_weight,one_mul]
  have hEq : weightedSourceDataL2 (-s) h hh = T x := by
    apply Lp.ext
    exact (weightedSourceDataL2_ae (-s) h hh).trans hT.symm
  rw [wNorm_eq (-s) h hh,wNorm_eq s g hg,hEq]
  exact T.le_opNorm x

private theorem normalized_scalar_full_norm
    (ch : HartreeChannel) (s : ℝ) (hs : 3/2 < s) (hs' : s < 2)
    (ζ : ℝ → ℝ) (hc : Continuous ζ) (hcs : HasCompactSupport ζ)
    (hz : (∫ r, ζ r*channelResonance ch r ∂halfLineMeasure) ≠ 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ F h : ℝ → ℝ,
      InWeightedL2 s F → InWeightedL2 (-s) h →
      ZeroSlopeDirichlet h → WeakChannelEquation ch h F →
      (∫ r, ζ r*h r ∂halfLineMeasure) = 0 →
      ExactPhysicalTails s h (channelPoissonSource ch h F) →
      wNorm (-s) h + wNorm s (channelPoissonSource ch h F) ≤ C*wNorm s F := by
  let z := (dressedTest_memLp ζ hc hcs).toLp (dressedTest ζ)
  have hz' : inner ℝ z (channelPsi ch) ≠ 0 := by
    change physicalTestFunctional ζ hc hcs (channelPsi ch) ≠ 0
    rwa [physicalTestFunctional_eval ζ hc hcs _ _ (channelPsi_ae ch)]
  obtain ⟨D,hD,hDb⟩ := normalized_hilbert_bound (channelK ch) (channelK_compact ch)
    z (channelPsi ch) hz' (channelK_kernel ch)
  let S := weightedSourceGreenOperator s (by linarith : 1<s)
  let T := exactWeightedGreenOperator s (by linarith : 1<s)
  let V := channelV ch
  refine ⟨1+(‖T‖+1)*(‖V‖*D*‖S‖+1),by positivity,?_⟩
  intro F h hF hh hb he hn ht
  let x := (dress_memLp s hs'.le h hh).toLp (dress h)
  have hx : (x:ℝ → ℝ) =ᵐ[halfLineMeasure] dress h :=
    (dress_memLp s hs'.le h hh).coeFn_toLp
  have hxg : inner ℝ z x = 0 := by
    change physicalTestFunctional ζ hc hcs x = 0
    exact (physicalTestFunctional_eval ζ hc hcs _ _ hx).trans hn
  have heq := (actual_weighted_weak_iff ch s hs hs'.le h F hh hF hb).2 he
  have hOp : (1-channelK ch) x = S (weightedSourceDataL2 s F hF) := by
    cases ch
    · exact minus_reverse_original_equation s hs hs'.le F h hF hh hb heq
    · exact plus_reverse_original_equation s hs hs'.le F h hF hh hb heq
  have hxB : ‖x‖ ≤ D*‖S‖*wNorm s F := by
    have h := hDb x hxg
    rw [hOp] at h
    rw [wNorm_eq s F hF,mul_assoc]
    exact h.trans (mul_le_mul_of_nonneg_left (S.le_opNorm _) hD.le)
  let g := channelPoissonSource ch h F
  have hg := ht.1
  have hP := channel_source_representative ch h F x hx
  have hp : InWeightedL2 s (undress (V x)) := undress_weighted _ s hs'.le
  have hgB : wNorm s g ≤ (‖V‖*D*‖S‖+1)*wNorm s F := by
    rw [wNorm_congr s hP]
    calc
      _ ≤ wNorm s (undress (V x))+wNorm s F := wNorm_add _ _ _ hp hF
      _ ≤ ‖V‖*‖x‖+wNorm s F := add_le_add
        ((weighted_undress_norm s hs'.le _).trans (V.le_opNorm x)) (le_refl _)
      _ ≤ ‖V‖*(D*‖S‖*wNorm s F)+wNorm s F :=
        by gcongr
      _ = _ := by ring
  have hi := (physical_source_integrable_and_first_moment s hs g hg).1
  have hG : h =ᵐ[halfLineMeasure] physicalGreen g := by
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with r hr
    exact (ht.2.1 r (le_of_lt hr)).trans (physicalGreen_split g hi r (le_of_lt hr)).symm
  have hB := exact_green_norm s hs g h hg hh hG
  calc
    wNorm (-s) h + wNorm s g ≤
        ‖T‖*((‖V‖*D*‖S‖+1)*wNorm s F) +
          (‖V‖*D*‖S‖+1)*wNorm s F :=
      add_le_add
        (hB.trans (mul_le_mul_of_nonneg_left hgB (norm_nonneg _))) hgB
    _ ≤ (1+(‖T‖+1)*(‖V‖*D*‖S‖+1))*wNorm s F := by
      nlinarith [wNorm_nonneg s F]

private def chargeDual (ch : HartreeChannel) (s : ℝ) (hs : 1/2 < s) : E :=
  match ch with
  | .minus => weightedPhaseSourceResonanceL2 s hs
  | .plus => weightedSourceResonanceL2 s hs

private theorem charge_bound (ch : HartreeChannel) (s : ℝ) (hs : 1/2 < s)
    (F : ℝ → ℝ) (hF : InWeightedL2 s F) :
    |channelPairing ch F| ≤ ‖chargeDual ch s hs‖*wNorm s F := by
  rw [wNorm_eq s F hF]
  cases ch
  · rw [← weightedPhaseSourceResonance_inner_data_eq_pairing s hs F hF]
    exact abs_real_inner_le_norm _ _
  · rw [← weightedSourceResonance_inner_data_eq_pairing s hs F hF]
    exact abs_real_inner_le_norm _ _


/-- Complete four-term bound in original proposition 20. The source,
normalized inverse and Poisson forcing are the actual two Hartree channels.
No inverse, compatibility or norm bound is assumed. -/
theorem original20_quantitative_affine
    (ch : HartreeChannel) (s R : ℝ) (hs : 3/2 < s) (hs' : s < 2)
    (hR : 2 ≤ R) (q ζ : ℝ → ℝ) (hq : ContDiff ℝ ∞ q)
    (hq0 : q 0 = 0) (hqD : deriv q 0 = 0) (hqfar : ∀ r > R, q r = r)
    (hζc : Continuous ζ) (hζs : HasCompactSupport ζ)
    (hζ : (∫ r, ζ r*channelResonance ch r ∂halfLineMeasure) ≠ 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ F₀ : ℝ → ℝ, InWeightedL2 s F₀ →
      let ell := -channelPairing ch F₀/channelLimit ch
      let F := fun r => F₀ r-ell*channelApply ch q r
      (∀ b : ℝ, channelPairing ch (fun r => F₀ r-b*channelApply ch q r) = 0 ↔
        b = ell) ∧ InWeightedL2 s F ∧
      ∃ h : ℝ → ℝ, ZeroSlopeDirichlet h ∧ InWeightedL2 (-s) h ∧
        WeakChannelEquation ch h F ∧
        (∫ r, ζ r*h r ∂halfLineMeasure) = 0 ∧
        ExactPhysicalTails s h (channelPoissonSource ch h F) ∧
        |ell| + wNorm s F + wNorm (-s) h +
          wNorm s (channelPoissonSource ch h F) ≤ C*wNorm s F₀ ∧
        ∀ k : ℝ → ℝ, ZeroSlopeDirichlet k → InWeightedL2 (-s) k →
          WeakChannelEquation ch k F →
          (∫ r, ζ r*k r ∂halfLineMeasure) = 0 →
          h =ᵐ[halfLineMeasure] k := by
  obtain ⟨B,hB,hBound⟩ := normalized_scalar_full_norm ch s hs hs' ζ hζc hζs hζ
  let A := ‖chargeDual ch s (by linarith : 1/2<s)‖/ |channelLimit ch|
  let Q := wNorm s (channelApply ch q)
  have hA : 0 ≤ A := by unfold A; positivity
  have hQ : 0 ≤ Q := wNorm_nonneg _ _
  refine ⟨1+A+(1+B)*(1+A*Q),by positivity,?_⟩
  intro F₀ hF₀
  dsimp only
  let ell := -channelPairing ch F₀/channelLimit ch
  let F := fun r => F₀ r-ell*channelApply ch q r
  obtain ⟨hcoef,hFw,h,hb,hh,he,hn,ht,hu⟩ :=
    original19_general_cutoff_weak_normalized ch s R hs hs' hR q F₀ ζ
      hq hq0 hqD hqfar hF₀ hζc hζs hζ
  have hEll : |ell| ≤ A*wNorm s F₀ := by
    unfold ell A
    rw [abs_div,abs_neg,div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (charge_bound ch s (by linarith) F₀ hF₀) (abs_nonneg _)
  have hqW := general_channel_source_weighted ch s R hs'.le hR q hq hqfar
  have hqNeg : InWeightedL2 s (fun r => (-ell)*channelApply ch q r) := by
    unfold InWeightedL2 at hqW ⊢
    have hEq : (fun r => affineJapaneseWeight s r*((-ell)*channelApply ch q r)) =
        (fun r => (-ell)*(affineJapaneseWeight s r*channelApply ch q r)) := by
      funext r
      ring
    rw [hEq]
    exact hqW.const_mul (-ell)
  have hFBound : wNorm s F ≤ (1+A*Q)*wNorm s F₀ := by
    have hEq : F = fun r => F₀ r+(-ell)*channelApply ch q r := by
      funext r
      unfold F
      ring
    rw [hEq]
    calc
      _ ≤ wNorm s F₀+wNorm s (fun r => (-ell)*channelApply ch q r) :=
        wNorm_add _ _ _ hF₀ hqNeg
      _ = wNorm s F₀+ |ell| * Q := by
        rw [wNorm_smul s _ hqW,abs_neg]
      _ ≤ wNorm s F₀+(A*wNorm s F₀)*Q :=
        add_le_add (le_refl _) (mul_le_mul_of_nonneg_right hEll hQ)
      _ = _ := by ring
  have hhgB := hBound F h hFw hh hb he hn ht
  refine ⟨hcoef,hFw,h,hb,hh,he,hn,ht,?_,hu⟩
  calc
    |ell| + wNorm s F + wNorm (-s) h + wNorm s (channelPoissonSource ch h F)
        ≤ A*wNorm s F₀ + (1+B)*wNorm s F := by linarith
    _ ≤ A*wNorm s F₀+(1+B)*((1+A*Q)*wNorm s F₀) :=
      add_le_add (le_refl _) (mul_le_mul_of_nonneg_left hFBound (by linarith))
    _ ≤ (1+A+(1+B)*(1+A*Q))*wNorm s F₀ := by
      nlinarith [wNorm_nonneg s F₀]

/-- The affine slope is a bounded real linear functional on the true
weighted source coordinate, rather than an arbitrary chosen coefficient. -/
def normalizationFunctional (ch : HartreeChannel) (s : ℝ) (hs : 1/2 < s) :
    E →L[ℝ] ℝ :=
  (-1/channelLimit ch) • innerSL ℝ (chargeDual ch s hs)

theorem normalizationFunctional_eval (ch : HartreeChannel) (s : ℝ) (hs : 1/2 < s)
    (F : ℝ → ℝ) (hF : InWeightedL2 s F) :
    normalizationFunctional ch s hs (weightedSourceDataL2 s F hF) =
      -channelPairing ch F/channelLimit ch := by
  change (-1/channelLimit ch) * inner ℝ (chargeDual ch s hs)
    (weightedSourceDataL2 s F hF) = _
  cases ch
  · rw [show chargeDual HartreeChannel.minus s hs =
      weightedPhaseSourceResonanceL2 s hs from rfl,
      weightedPhaseSourceResonance_inner_data_eq_pairing]
    ring
  · rw [show chargeDual HartreeChannel.plus s hs =
      weightedSourceResonanceL2 s hs from rfl,
      weightedSourceResonance_inner_data_eq_pairing]
    ring

/-- Every actual zero-slope Dirichlet solution has zero threshold charge.
This is the necessary Fredholm condition, derived from the concrete left
kernel and the actual Green-source pairing. -/
theorem channel_solution_charge_zero
    (ch : HartreeChannel) (s : ℝ) (hs : 3/2 < s) (hs' : s ≤ 2)
    (F h : ℝ → ℝ) (hF : InWeightedL2 s F) (hh : InWeightedL2 (-s) h)
    (hb : ZeroSlopeDirichlet h)
    (he : channelApply ch h =ᵐ[halfLineMeasure] F) : channelPairing ch F = 0 := by
  cases ch
  · have hop := minus_reverse_original_equation s hs hs' F h hF hh hb he
    have hmem : weightedSourceFredholmRightHandSide s (by linarith) F hF ∈
        (1-weightedPhaseBirman).range := ⟨_,hop⟩
    have hzero := (phaseFredholmSource_mem_range_iff _).mp hmem
    unfold weightedSourceFredholmRightHandSide at hzero
    rw [weightedPhaseSourceGreen_cokernel_pairing,
      weightedPhaseSourceResonance_inner_data_eq_pairing] at hzero
    linarith
  · have hop := plus_reverse_original_equation s hs hs' F h hF hh hb he
    have hmem : weightedSourceFredholmRightHandSide s (by linarith) F hF ∈
        (1-weightedBirmanSchwingerOperator).range := ⟨_,hop⟩
    rw [one_sub_range_eq_adjointKernel_orthogonal weightedBirmanSchwingerOperator_compact,
      adjoint_one_sub_weightedBirmanSchwinger_kernel,
      Submodule.mem_orthogonal_singleton_iff_inner_right] at hmem
    unfold weightedSourceFredholmRightHandSide at hmem
    rw [weightedSourceGreen_cokernel_pairing,
      weightedSourceResonance_inner_data_eq_pairing] at hmem
    exact hmem

/-- Representatives of compactly supported Dirichlet perturbations. Local
absolute continuity of the first derivative is sufficient; no smoothness
of all orders is required. In particular this covers the H2_loc class
used by the manuscript, with its regular Dirichlet representative. -/
structure CompactDirichletRegular (q : ℝ → ℝ) : Prop where
  continuous : ContinuousOn q (Ici 0)
  diff : DifferentiableOn ℝ q (Ioi 0)
  val0 : q 0 = 0
  derivAC : ∀ a b : ℝ, 0 < a → a ≤ b → AbsolutelyContinuousOnInterval (deriv q) a b
  upperSupport : ∃ R : ℝ, 0 ≤ R ∧ ∀ r > R, q r = 0

private theorem compact_dirichlet_weighted (s : ℝ) (q : ℝ → ℝ)
    (hq : CompactDirichletRegular q) : InWeightedL2 s q := by
  obtain ⟨R,hR,hfar⟩ := hq.upperSupport
  have hc : ContinuousOn (fun r => affineJapaneseWeight s r*q r) (Ici 0) :=
    (affineJapaneseWeight_continuous s).continuousOn.mul hq.continuous
  have hcR : ContinuousOn (fun r => (affineJapaneseWeight s r*q r)^2) (Icc 0 R) :=
    (hc.pow 2).mono (fun _ hr => hr.1)
  have hcompact : IntegrableOn (fun r => (affineJapaneseWeight s r*q r)^2) (Ioc 0 R) :=
    (hcR.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
  have htail : IntegrableOn (fun r => (affineJapaneseWeight s r*q r)^2) (Ioi R) := by
    refine integrableOn_zero.congr_fun ?_ measurableSet_Ioi
    intro r hr
    simp [hfar r hr]
  unfold InWeightedL2
  apply (memLp_two_iff_integrable_sq
    ((hc.mono Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi)).2
  change IntegrableOn (fun r => (affineJapaneseWeight s r*q r)^2) (Ioi (0:ℝ))
  rw [← Ioc_union_Ioi_eq_Ioi hR]
  exact hcompact.union htail

private theorem compact_dirichlet_zero_slope (q : ℝ → ℝ)
    (hq : CompactDirichletRegular q) : ZeroSlopeDirichlet q := by
  refine ⟨hq.diff, (hq.continuous 0 (by simp)).mono Ioi_subset_Ici_self,
    hq.val0, hq.derivAC, ?_⟩
  obtain ⟨R,_,hf⟩ := hq.upperSupport
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_gt_atTop R] with r hr
  have hD : HasDerivAt q 0 r := by
    apply (hasDerivAt_const r (0:ℝ)).congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds hr] with t ht
    exact hf t ht
  exact hD.deriv.symm

/-- Original item 20: changing a model tail by a compact Dirichlet regular
perturbation does not change its affine coefficient. The a.e. identity is
exactly the difference of the two residual equations with the same source.
No zero-charge or equality of normalization coefficients is an assumption. -/
theorem original20_model_tail_invariance
    (ch : HartreeChannel) (s : ℝ) (hs : 3/2 < s) (hs' : s ≤ 2)
    (F₁ F₂ q : ℝ → ℝ) (h₁ : InWeightedL2 s F₁) (h₂ : InWeightedL2 s F₂)
    (hq : CompactDirichletRegular q)
    (hres : channelApply ch q =ᵐ[halfLineMeasure] fun r => F₁ r-F₂ r) :
    -channelPairing ch F₁/channelLimit ch = -channelPairing ch F₂/channelLimit ch := by
  have hF : InWeightedL2 s (fun r => F₁ r-F₂ r) := by
    unfold InWeightedL2 at h₁ h₂ ⊢
    convert h₁.sub h₂ using 1
    funext r
    simp only [Pi.sub_apply,mul_sub]
  have hz := channel_solution_charge_zero ch s hs hs' (fun r => F₁ r-F₂ r) q hF
    (compact_dirichlet_weighted (-s) q hq) (compact_dirichlet_zero_slope q hq) hres
  have hi := channel_data_pairing_integrableOn ch s (by linarith) F₁ h₁
  have hj := channel_data_pairing_integrableOn ch s (by linarith) F₂ h₂
  have hpair : channelPairing ch (fun r => F₁ r-F₂ r) =
      channelPairing ch F₁-channelPairing ch F₂ := by
    unfold channelPairing
    simp only [mul_sub]
    exact integral_sub hi hj
  rw [hpair] at hz
  rw [sub_eq_zero.mp hz]

/-- Any two smooth affine cutoffs have exactly the same unique coefficient,
including cutoffs with different transition radii. -/
theorem original20_cutoff_invariance
    (ch : HartreeChannel) (s R₁ R₂ : ℝ) (hs : 1/2 < s) (hs' : s ≤ 2)
    (hR₁ : 2 ≤ R₁) (hR₂ : 2 ≤ R₂) (q₁ q₂ F : ℝ → ℝ)
    (hq₁ : ContDiff ℝ ∞ q₁) (hq₂ : ContDiff ℝ ∞ q₂)
    (h₁0 : q₁ 0 = 0) (h₂0 : q₂ 0 = 0)
    (h₁D : deriv q₁ 0 = 0) (h₂D : deriv q₂ 0 = 0)
    (h₁far : ∀ r > R₁, q₁ r = r) (h₂far : ∀ r > R₂, q₂ r = r)
    (hF : InWeightedL2 s F) :
    ∀ a : ℝ,
      (channelPairing ch (fun r => F r-a*channelApply ch q₁ r) = 0 ↔
        a = -channelPairing ch F/channelLimit ch) ∧
      (channelPairing ch (fun r => F r-a*channelApply ch q₂ r) = 0 ↔
        a = -channelPairing ch F/channelLimit ch) := by
  intro a
  exact ⟨(general_affine_corrected_source ch s R₁ hs hs' hR₁ q₁ F
    hq₁ h₁0 h₁D h₁far hF a).2,
    (general_affine_corrected_source ch s R₂ hs hs' hR₂ q₂ F
    hq₂ h₂0 h₂D h₂far hF a).2⟩

/-- Distributional version of model-tail invariance. This permits the common
source itself to be a distribution; only the two residuals must be weighted
L2 functions, as in the original manuscript. -/
theorem original20_model_tail_distribution_invariance
    (ch : HartreeChannel) (s : ℝ) (hs : 3/2 < s) (hs' : s ≤ 2)
    (F₁ F₂ q : ℝ → ℝ) (h₁ : InWeightedL2 s F₁) (h₂ : InWeightedL2 s F₂)
    (hq : CompactDirichletRegular q)
    (hres : WeakChannelEquation ch q (fun r => F₁ r-F₂ r)) :
    -channelPairing ch F₁/channelLimit ch = -channelPairing ch F₂/channelLimit ch := by
  have hF : InWeightedL2 s (fun r => F₁ r-F₂ r) := by
    unfold InWeightedL2 at h₁ h₂ ⊢
    convert h₁.sub h₂ using 1
    funext r
    simp only [Pi.sub_apply,mul_sub]
  exact original20_model_tail_invariance ch s hs hs' F₁ F₂ q h₁ h₂ hq
    ((actual_weighted_weak_iff ch s hs hs' q (fun r => F₁ r-F₂ r)
      (compact_dirichlet_weighted (-s) q hq) hF
      (compact_dirichlet_zero_slope q hq)).mpr hres)


/-- One complete terminal statement for manuscript proposition 20:
all four quantitative norms, invariance under compact Dirichlet changes
of the model tail, and invariance under arbitrary admissible affine cutoffs. -/
theorem original20_quantitative_and_cutoff_invariant
    (ch : HartreeChannel) (s R : ℝ) (hs : 3/2 < s) (hs' : s < 2)
    (hR : 2 ≤ R) (q ζ : ℝ → ℝ) (hq : ContDiff ℝ ∞ q)
    (hq0 : q 0 = 0) (hqD : deriv q 0 = 0) (hqfar : ∀ r > R, q r = r)
    (hζc : Continuous ζ) (hζs : HasCompactSupport ζ)
    (hζ : (∫ r, ζ r*channelResonance ch r ∂halfLineMeasure) ≠ 0) :
    (∃ C : ℝ, 0 < C ∧ ∀ F₀ : ℝ → ℝ, InWeightedL2 s F₀ →
      let ell := -channelPairing ch F₀/channelLimit ch
      let F := fun r => F₀ r-ell*channelApply ch q r
      (∀ b : ℝ, channelPairing ch (fun r => F₀ r-b*channelApply ch q r) = 0 ↔
        b = ell) ∧ InWeightedL2 s F ∧
      ∃ h : ℝ → ℝ, ZeroSlopeDirichlet h ∧ InWeightedL2 (-s) h ∧
        WeakChannelEquation ch h F ∧
        (∫ r, ζ r*h r ∂halfLineMeasure) = 0 ∧
        ExactPhysicalTails s h (channelPoissonSource ch h F) ∧
        |ell| + wNorm s F + wNorm (-s) h +
          wNorm s (channelPoissonSource ch h F) ≤ C*wNorm s F₀ ∧
        ∀ k : ℝ → ℝ, ZeroSlopeDirichlet k → InWeightedL2 (-s) k →
          WeakChannelEquation ch k F →
          (∫ r, ζ r*k r ∂halfLineMeasure) = 0 →
          h =ᵐ[halfLineMeasure] k) ∧
    (∀ F₁ F₂ p : ℝ → ℝ, InWeightedL2 s F₁ → InWeightedL2 s F₂ →
      CompactDirichletRegular p →
      WeakChannelEquation ch p (fun r => F₁ r-F₂ r) →
      -channelPairing ch F₁/channelLimit ch = -channelPairing ch F₂/channelLimit ch) ∧
    (∀ R₂ : ℝ, 2 ≤ R₂ → ∀ q₂ : ℝ → ℝ, ContDiff ℝ ∞ q₂ →
      q₂ 0 = 0 → deriv q₂ 0 = 0 → (∀ r > R₂, q₂ r = r) →
      ∀ F : ℝ → ℝ, InWeightedL2 s F → ∀ a : ℝ,
      (channelPairing ch (fun r => F r-a*channelApply ch q r) = 0 ↔
        a = -channelPairing ch F/channelLimit ch) ∧
      (channelPairing ch (fun r => F r-a*channelApply ch q₂ r) = 0 ↔
        a = -channelPairing ch F/channelLimit ch)) := by
  refine ⟨original20_quantitative_affine ch s R hs hs' hR q ζ
    hq hq0 hqD hqfar hζc hζs hζ, ?_, ?_⟩
  · intro F₁ F₂ p h₁ h₂ hp he
    exact original20_model_tail_distribution_invariance ch s hs hs'.le F₁ F₂ p h₁ h₂ hp he
  · intro R₂ hR₂ q₂ hq₂ hq₂0 hq₂D hq₂far F hF a
    exact original20_cutoff_invariance ch s R R₂ (by linarith) hs'.le hR hR₂ q q₂ F
      hq hq₂ hq0 hq₂0 hqD hq₂D hqfar hq₂far hF a


#print axioms original20_quantitative_affine
#print axioms normalizationFunctional_eval
#print axioms channel_solution_charge_zero
#print axioms original20_model_tail_invariance
#print axioms original20_model_tail_distribution_invariance
#print axioms original20_cutoff_invariance
#print axioms original20_quantitative_and_cutoff_invariant
end HBL.V7.Item20
