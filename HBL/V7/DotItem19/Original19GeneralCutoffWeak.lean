import HBL.V7.DotItem19.Item19PhysicalNormalizedTails
import HBL.V7.GeneralAffineWeightedSource
import HBL.V7.DirichletWeakEquivalence

noncomputable section
open Filter Set MeasureTheory
open scoped Topology ContDiff
namespace HBL.V7.Item19
open HBL.Modulation.AffineTail HBL.Modulation.Monopole HBL.L2Kernel
open HBL.V7.DirichletWeakSecondDerivative

/-- A weighted correction and weighted forcing give the actual weighted
Poisson source, without a local integrability assumption on the solution. -/
theorem actual_poisson_source_weighted (ch : HartreeChannel) (σ : ℝ)
    (hσ : σ ≤ 2) (h F : ℝ → ℝ) (hh : InWeightedL2 (-σ) h)
    (hF : InWeightedL2 σ F) :
    InWeightedL2 σ (channelPoissonSource ch h F) := by
  let x := (dress_memLp σ hσ h hh).toLp (dress h)
  have hx : (x : ℝ → ℝ) =ᵐ[halfLineMeasure] dress h :=
    (dress_memLp σ hσ h hh).coeFn_toLp
  cases ch
  · let p := undress ((3 : ℝ) • x)
    have hp := undress_weighted ((3 : ℝ) • x) σ hσ
    have he : p + F =ᵐ[halfLineMeasure]
        channelPoissonSource HartreeChannel.minus h F := by
      filter_upwards [actual_minus_undress x h hx] with r hr
      change p r + F r = F r + potential r * h r
      change p r = potential r * h r at hr
      rw [hr, add_comm]
    have hw : InWeightedL2 σ (p+F) := by
      unfold InWeightedL2
      convert hp.add hF using 1
      funext r
      simp only [Pi.add_apply, mul_add, p]
    unfold InWeightedL2 at hw ⊢
    exact MemLp.ae_eq (he.mono fun r hr => congrArg (affineJapaneseWeight σ r * ·) hr) hw
  · let p := undress (weightedPotentialOperator x)
    have hp := undress_weighted (weightedPotentialOperator x) σ hσ
    have he : p + F =ᵐ[halfLineMeasure]
        channelPoissonSource HartreeChannel.plus h F := by
      filter_upwards [actual_plus_undress x h hx] with r hr
      rw [physicalHartree_eq_nonlocalApply] at hr
      change p r + F r = F r + 3 * potential r * h r + nonlocalApply h r
      change p r = (9 / (1+r^2)^2) * h r + nonlocalApply h r at hr
      rw [hr,potential]
      ring
    have hw : InWeightedL2 σ (p+F) := by
      unfold InWeightedL2
      convert hp.add hF using 1
      funext r
      simp only [Pi.add_apply, mul_add, p]
    unfold InWeightedL2 at hw ⊢
    exact MemLp.ae_eq (he.mono fun r hr => congrArg (affineJapaneseWeight σ r * ·) hr) hw

/-- Distributional equation on the open half-line. -/
def WeakChannelEquation (ch : HartreeChannel) (h F : ℝ → ℝ) : Prop :=
  ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
    tsupport φ ⊆ Ioi 0 →
    -(∫ r, h r * deriv (deriv φ) r ∂halfLineMeasure) =
      ∫ r, channelPoissonSource ch h F r * φ r ∂halfLineMeasure

theorem actual_weighted_weak_iff (ch : HartreeChannel) (σ : ℝ)
    (hσlo : 3/2 < σ) (hσhi : σ ≤ 2) (h F : ℝ → ℝ)
    (hh : InWeightedL2 (-σ) h) (hF : InWeightedL2 σ F)
    (hb : ZeroSlopeDirichlet h) :
    (channelApply ch h =ᵐ[halfLineMeasure] F) ↔ WeakChannelEquation ch h F := by
  have hg := actual_poisson_source_weighted ch σ hσhi h F hh hF
  have hi := (physical_source_integrable_and_first_moment σ hσlo _ hg).1
  have hl : LocallyIntegrableOn (channelPoissonSource ch h F) (Ioi 0) volume := by
    rw [locallyIntegrableOn_iff isOpen_Ioi.isLocallyClosed]
    intro K hK _
    exact (show IntegrableOn (channelPoissonSource ch h F) (Ioi 0) volume from hi).mono_set hK
  exact actual_channel_weak_iff ch h F hb.diff hb.derivAC hl

/-- General cutoff, not only the historical fixed cutoff. The two original
channels use the exact operators and arbitrary nonorthogonal test gauge.
This is the first (general inverse) part of original item 19. The particular
three-dimensional real-correction construction is a separate remaining part. -/
theorem original19_general_cutoff_weak_normalized
    (ch : HartreeChannel) (σ R : ℝ) (hσlo : 3/2 < σ) (hσhi : σ < 2)
    (hR : 2 ≤ R) (q F₀ ζ : ℝ → ℝ) (hq : ContDiff ℝ ∞ q)
    (hq0 : q 0 = 0) (hqD0 : deriv q 0 = 0)
    (hqfar : ∀ r, R < r → q r = r)
    (hF₀ : InWeightedL2 σ F₀) (hζc : Continuous ζ) (hζs : HasCompactSupport ζ)
    (hζ : (∫ r, ζ r * channelResonance ch r ∂halfLineMeasure) ≠ 0) :
    let a := -channelPairing ch F₀ / channelLimit ch
    let F := fun r => F₀ r - a * channelApply ch q r
    (∀ b : ℝ, channelPairing ch (fun r => F₀ r - b * channelApply ch q r) = 0 ↔ b = a) ∧
    InWeightedL2 σ F ∧
    (∃ h : ℝ → ℝ, ZeroSlopeDirichlet h ∧ InWeightedL2 (-σ) h ∧
      WeakChannelEquation ch h F ∧ (∫ r, ζ r*h r ∂halfLineMeasure) = 0 ∧
      ExactPhysicalTails σ h (channelPoissonSource ch h F) ∧
      ∀ k : ℝ → ℝ, ZeroSlopeDirichlet k → InWeightedL2 (-σ) k →
        WeakChannelEquation ch k F →
        (∫ r, ζ r*k r ∂halfLineMeasure) = 0 → h =ᵐ[halfLineMeasure] k) := by
  dsimp only
  let a := -channelPairing ch F₀ / channelLimit ch
  let F := fun r => F₀ r - a * channelApply ch q r
  have ha (b : ℝ) := general_affine_corrected_source ch σ R (by linarith) hσhi.le
    hR q F₀ hq hq0 hqD0 hqfar hF₀ b
  have hw : InWeightedL2 σ F := (ha a).1
  have hc : channelPairing ch F = 0 := (ha a).2.mpr rfl
  refine ⟨fun b => (ha b).2, hw, ?_⟩
  cases ch
  · obtain ⟨h,hb,hh,he,hn,ht,hu⟩ := minus_original_normalized_with_exact_tails
      σ hσlo hσhi.le F ζ hw hc hζc hζs hζ
    have hsource : channelPoissonSource HartreeChannel.minus h F =
        (fun r => potential r * h r + F r) := by
      funext r
      simp [channelPoissonSource, add_comm]
    refine ⟨h,hb,hh,(actual_weighted_weak_iff .minus σ hσlo hσhi.le h F hh hw hb).mp he,hn,?_,?_⟩
    · rw [hsource]
      exact ht
    · intro k hbk hk hweak hnk
      exact hu k hbk hk ((actual_weighted_weak_iff .minus σ hσlo hσhi.le k F hk hw hbk).mpr hweak) hnk
  · obtain ⟨h,hb,hh,he,hn,ht,hu⟩ := plus_original_normalized_with_exact_tails
      σ hσlo hσhi.le F ζ hw hc hζc hζs hζ
    have hsource : channelPoissonSource HartreeChannel.plus h F =
        (fun r => (9 / (1+r^2)^2) * h r + nonlocalApply h r + F r) := by
      funext r
      unfold channelPoissonSource potential
      ring
    refine ⟨h,hb,hh,(actual_weighted_weak_iff .plus σ hσlo hσhi.le h F hh hw hb).mp he,hn,?_,?_⟩
    · rw [hsource]
      exact ht
    · intro k hbk hk hweak hnk
      exact hu k hbk hk ((actual_weighted_weak_iff .plus σ hσlo hσhi.le k F hk hw hbk).mpr hweak) hnk

#check @original19_general_cutoff_weak_normalized
#print axioms original19_general_cutoff_weak_normalized
end HBL.V7.Item19
