import HBL.V7.DotItem19.Original19GeneralCutoffWeak
import HBL.FredholmCokernelAlternative
import HBL.V7.DotItem19.Item19ExactWeightedGreen

noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace
namespace HBL.V7.Item21
open HBL.Modulation.AffineTail HBL.Modulation.Monopole HBL.L2Kernel
open HBL.V7.Item19 HBL.V7.DirichletWeakSecondDerivative HBL.Fredholm

abbrev E := RealL2 halfLineMeasure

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
        rw [hxa,← Real.norm_eq_abs,norm_smul]
        exact norm_add_le _ _
      _ ≤ ‖(u:E)‖+(‖z‖*‖(u:E)‖/ |inner ℝ z ψ|)*‖ψ‖ :=
        add_le_add_left (mul_le_mul_of_nonneg_right haB (norm_nonneg _)) _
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

private theorem normalized_scalar_norm
    (ch : HartreeChannel) (s : ℝ) (hs : 3/2 < s) (hs' : s < 2)
    (ζ : ℝ → ℝ) (hc : Continuous ζ) (hcs : HasCompactSupport ζ)
    (hz : (∫ r, ζ r*channelResonance ch r ∂halfLineMeasure) ≠ 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ F h : ℝ → ℝ,
      InWeightedL2 s F → InWeightedL2 (-s) h →
      ZeroSlopeDirichlet h → WeakChannelEquation ch h F →
      (∫ r, ζ r*h r ∂halfLineMeasure) = 0 →
      ExactPhysicalTails s h (channelPoissonSource ch h F) →
      wNorm (-s) h ≤ C*wNorm s F := by
  let z := (dressedTest_memLp ζ hc hcs).toLp (dressedTest ζ)
  have hz' : inner ℝ z (channelPsi ch) ≠ 0 := by
    change physicalTestFunctional ζ hc hcs (channelPsi ch) ≠ 0
    rwa [physicalTestFunctional_eval ζ hc hcs _ _ (channelPsi_ae ch)]
  obtain ⟨D,hD,hDb⟩ := normalized_hilbert_bound (channelK ch) (channelK_compact ch)
    z (channelPsi ch) hz' (channelK_kernel ch)
  let S := weightedSourceGreenOperator s (by linarith : 1<s)
  let T := exactWeightedGreenOperator s (by linarith : 1<s)
  let V := channelV ch
  refine ⟨1+‖T‖*(‖V‖*D*‖S‖+1),by positivity,?_⟩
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
      _ ≤ ‖V‖*‖x‖+wNorm s F := add_le_add_right
        ((weighted_undress_norm s hs'.le _).trans (V.le_opNorm x)) _
      _ ≤ ‖V‖*(D*‖S‖*wNorm s F)+wNorm s F :=
        by gcongr
      _ = _ := by ring
  have hi := (physical_source_integrable_and_first_moment s hs g hg).1
  have hG : h =ᵐ[halfLineMeasure] physicalGreen g := by
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with r hr
    exact (ht.2.1 r (le_of_lt hr)).trans (physicalGreen_split g hi r (le_of_lt hr)).symm
  have hB := exact_green_norm s hs g h hg hh hG
  calc
    wNorm (-s) h ≤ ‖T‖*((‖V‖*D*‖S‖+1)*wNorm s F) :=
      hB.trans (mul_le_mul_of_nonneg_left hgB (norm_nonneg _))
    _ ≤ (1+‖T‖*(‖V‖*D*‖S‖+1))*wNorm s F := by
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

private theorem scalar_affine_quantitative
    (ch : HartreeChannel) (s R : ℝ) (hs : 3/2 < s) (hs' : s < 2)
    (hR : 2 ≤ R) (q ζ : ℝ → ℝ) (hq : ContDiff ℝ ∞ q)
    (hq0 : q 0 = 0) (hqD : deriv q 0 = 0) (hqfar : ∀ r > R, q r = r)
    (hζc : Continuous ζ) (hζs : HasCompactSupport ζ)
    (hζ : (∫ r, ζ r*channelResonance ch r ∂halfLineMeasure) ≠ 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ F₀ : ℝ → ℝ, InWeightedL2 s F₀ →
      let ell := -channelPairing ch F₀/channelLimit ch
      let F := fun r => F₀ r-ell*channelApply ch q r
      InWeightedL2 s F ∧
      ∃ h : ℝ → ℝ, ZeroSlopeDirichlet h ∧ InWeightedL2 (-s) h ∧
        WeakChannelEquation ch h F ∧
        (∫ r, ζ r*h r ∂halfLineMeasure) = 0 ∧
        |ell| + wNorm (-s) h ≤ C*wNorm s F₀ ∧
        ∀ k : ℝ → ℝ, ZeroSlopeDirichlet k → InWeightedL2 (-s) k →
          WeakChannelEquation ch k F →
          (∫ r, ζ r*k r ∂halfLineMeasure) = 0 →
          h =ᵐ[halfLineMeasure] k := by
  obtain ⟨B,hB,hBound⟩ := normalized_scalar_norm ch s hs hs' ζ hζc hζs hζ
  let A := ‖chargeDual ch s (by linarith : 1/2<s)‖/ |channelLimit ch|
  let Q := wNorm s (channelApply ch q)
  have hA : 0 ≤ A := by unfold A; positivity
  have hQ : 0 ≤ Q := wNorm_nonneg _ _
  refine ⟨1+A+B*(1+A*Q),by positivity,?_⟩
  intro F₀ hF₀
  dsimp only
  let ell := -channelPairing ch F₀/channelLimit ch
  let F := fun r => F₀ r-ell*channelApply ch q r
  obtain ⟨_,hFw,h,hb,hh,he,hn,ht,hu⟩ :=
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
        add_le_add_left (mul_le_mul_of_nonneg_right hEll hQ) _
      _ = _ := by ring
  have hhB := hBound F h hFw hh hb he hn ht
  refine ⟨hFw,h,hb,hh,he,hn,?_,hu⟩
  calc
    |ell| + wNorm (-s) h ≤ A*wNorm s F₀+B*wNorm s F :=
      add_le_add hEll hhB
    _ ≤ A*wNorm s F₀+B*((1+A*Q)*wNorm s F₀) :=
      add_le_add_left (mul_le_mul_of_nonneg_left hFBound hB.le) _
    _ ≤ (1+A+B*(1+A*Q))*wNorm s F₀ := by
      nlinarith [wNorm_nonneg s F₀]

/-- Crossed original item 21, written in the residual coordinates G01,G02.
The crossed weak equations are exactly A(b0+ell*q+h)=F after subtracting
A b0; no background regularity or extra compatibility is used. The
norm below is the actual two-component weighted Euclidean L2 norm. -/
def pairNorm (s : ℝ) (f g : ℝ → ℝ) : ℝ :=
  Real.sqrt (wNorm s f^2+wNorm s g^2)

theorem original21_crossed_normalization
    (s R : ℝ) (hs : 3/2 < s) (hs' : s < 2) (hR : 2 ≤ R)
    (q ζp ζm : ℝ → ℝ) (hq : ContDiff ℝ ∞ q) (hq0 : q 0 = 0)
    (hqD : deriv q 0 = 0) (hqfar : ∀ r > R, q r = r)
    (hcp : Continuous ζp) (hsp : HasCompactSupport ζp)
    (hzp : (∫ r, ζp r*resonancePlus r ∂halfLineMeasure) ≠ 0)
    (hcm : Continuous ζm) (hsm : HasCompactSupport ζm)
    (hzm : (∫ r, ζm r*resonanceMinus r ∂halfLineMeasure) ≠ 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ G₁ G₂ : ℝ → ℝ,
      InWeightedL2 s G₁ → InWeightedL2 s G₂ →
      let em := -channelPairing HartreeChannel.minus G₁/channelLimit HartreeChannel.minus
      let ep := channelPairing HartreeChannel.plus G₂/channelLimit HartreeChannel.plus
      let Fm := fun r => G₁ r-em*hMinusApply q r
      let Fp := fun r => -G₂ r-ep*hPlusApply q r
      ∃ hp hm : ℝ → ℝ,
        ZeroSlopeDirichlet hp ∧ ZeroSlopeDirichlet hm ∧
        InWeightedL2 (-s) hp ∧ InWeightedL2 (-s) hm ∧
        (∫ r, ζp r*hp r ∂halfLineMeasure) = 0 ∧
        (∫ r, ζm r*hm r ∂halfLineMeasure) = 0 ∧
        WeakChannelEquation .minus hm Fm ∧ WeakChannelEquation .plus hp Fp ∧
        |ep| +  |em| + pairNorm (-s) hp hm ≤ C*pairNorm s G₁ G₂ ∧
        (∀ kp km : ℝ → ℝ, ZeroSlopeDirichlet kp → ZeroSlopeDirichlet km →
          InWeightedL2 (-s) kp → InWeightedL2 (-s) km →
          (∫ r, ζp r*kp r ∂halfLineMeasure) = 0 →
          (∫ r, ζm r*km r ∂halfLineMeasure) = 0 →
          WeakChannelEquation .minus km Fm → WeakChannelEquation .plus kp Fp →
          (hp =ᵐ[halfLineMeasure] kp) ∧ (hm =ᵐ[halfLineMeasure] km)) := by
  obtain ⟨Cp,hCp,hP⟩ := scalar_affine_quantitative .plus s R hs hs' hR q ζp
    hq hq0 hqD hqfar hcp hsp hzp
  obtain ⟨Cm,hCm,hM⟩ := scalar_affine_quantitative .minus s R hs hs' hR q ζm
    hq hq0 hqD hqfar hcm hsm hzm
  refine ⟨Cp+Cm,by positivity,?_⟩
  intro G₁ G₂ h₁ h₂
  dsimp only
  let em := -channelPairing HartreeChannel.minus G₁/channelLimit HartreeChannel.minus
  let ep := channelPairing HartreeChannel.plus G₂/channelLimit HartreeChannel.plus
  let Gp := fun r => -G₂ r
  have hGp : InWeightedL2 s Gp := by
    unfold InWeightedL2 at h₂ ⊢
    have he : (fun r => affineJapaneseWeight s r * Gp r) =
        -(fun r => affineJapaneseWeight s r * G₂ r) := by
      funext r
      simp only [Gp, mul_neg, Pi.neg_apply]
    rw [he]
    exact h₂.neg
  have hCharge : -channelPairing HartreeChannel.plus Gp/channelLimit HartreeChannel.plus = ep := by
    unfold channelPairing Gp ep
    have he : (fun r => resonancePlus r * -G₂ r) =
        -(fun r => resonancePlus r * G₂ r) := by
      funext r
      simp only [Pi.neg_apply, mul_neg]
    change -(∫ r in Ioi (0:ℝ), resonancePlus r * -G₂ r) / channelLimit HartreeChannel.plus =
        (∫ r in Ioi (0:ℝ), resonancePlus r * G₂ r) / channelLimit HartreeChannel.plus
    rw [he, integral_neg, neg_neg]
  have hGpNorm : wNorm s Gp = wNorm s G₂ := by
    have he : Gp = fun r => (-1:ℝ)*G₂ r := by funext r; simp [Gp]
    rw [he,wNorm_smul s G₂ h₂]
    norm_num
  obtain ⟨_,hp,hbp,hwp,hep,hnp,hNp,hup⟩ := hP Gp hGp
  obtain ⟨_,hm,hbm,hwm,hem,hnm,hNm,hum⟩ := hM G₁ h₁
  rw [hCharge,hGpNorm] at hNp
  rw [hCharge] at hep hup
  have hSqrt (f g : ℝ → ℝ) (s : ℝ) :
      pairNorm s f g ≤ wNorm s f+wNorm s g := by
    unfold pairNorm
    have h1 := wNorm_nonneg s f
    have h2 := wNorm_nonneg s g
    have hh := Real.sq_sqrt (show 0 ≤ wNorm s f^2+wNorm s g^2 by positivity)
    nlinarith [Real.sqrt_nonneg (wNorm s f^2+wNorm s g^2),mul_nonneg h1 h2]
  have h1B : wNorm s G₁ ≤ pairNorm s G₁ G₂ := by
    unfold pairNorm
    have hh := Real.sq_sqrt (show 0 ≤ wNorm s G₁^2+wNorm s G₂^2 by positivity)
    nlinarith [wNorm_nonneg s G₁,Real.sqrt_nonneg (wNorm s G₁^2+wNorm s G₂^2),sq_nonneg (wNorm s G₂)]
  have h2B : wNorm s G₂ ≤ pairNorm s G₁ G₂ := by
    unfold pairNorm
    have hh := Real.sq_sqrt (show 0 ≤ wNorm s G₁^2+wNorm s G₂^2 by positivity)
    nlinarith [wNorm_nonneg s G₂,Real.sqrt_nonneg (wNorm s G₁^2+wNorm s G₂^2),sq_nonneg (wNorm s G₁)]
  refine ⟨hp,hm,hbp,hbm,hwp,hwm,hnp,hnm,hem,hep,?_,?_⟩
  calc
    _ ≤ (|ep| + wNorm (-s) hp)+(|em| + wNorm (-s) hm) := by
      linarith [hSqrt hp hm (-s)]
    _ ≤ Cp*wNorm s G₂+Cm*wNorm s G₁ := add_le_add hNp hNm
    _ ≤ Cp*pairNorm s G₁ G₂+Cm*pairNorm s G₁ G₂ :=
      add_le_add (mul_le_mul_of_nonneg_left h2B hCp.le) (mul_le_mul_of_nonneg_left h1B hCm.le)
    _ = _ := by ring
  intro kp km hkp hkm hkwp hkwm hknp hknm hkem hkep
  exact ⟨hup kp hkp hkwp hkep hknp,hum km hkm hkwm hkem hknm⟩

#check @original21_crossed_normalization
#print axioms original21_crossed_normalization
end HBL.V7.Item21
