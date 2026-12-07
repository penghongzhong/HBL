import HBL.V7.DirichletWeakAllTests
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

noncomputable section
open MeasureTheory Set Filter
open scoped ContDiff Topology
namespace HBL.V7.DirichletWeakSecondDerivative
open HBL.Modulation.AffineTail

theorem second_deriv_locallyIntegrable (h : ℝ → ℝ)
    (hac : ∀ a b : ℝ, 0 < a → a ≤ b →
      AbsolutelyContinuousOnInterval (deriv h) a b) :
    LocallyIntegrableOn (deriv (deriv h)) (Ioi 0) volume := by
  rw [locallyIntegrableOn_iff isOpen_Ioi.isLocallyClosed]
  intro K hK hc
  by_cases hn : K.Nonempty
  · obtain ⟨l,hl⟩ := hc.exists_isLeast hn
    obtain ⟨u,hu⟩ := hc.exists_isGreatest hn
    have hpos : 0 < l := hK hl.1
    have hlu : l ≤ u := hl.2 hu.1
    have hi := (hac l u hpos hlu).intervalIntegrable_deriv
    have hi' : IntegrableOn (deriv (deriv h)) (Icc l u) volume :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hlu).mp hi
    exact hi'.mono_set (fun r hr => ⟨hl.2 hr,hu.2 hr⟩)
  · rw [Set.not_nonempty_iff_eq_empty.mp hn]
    exact integrableOn_empty

private theorem test_product_integrable (f φ : ℝ → ℝ)
    (hf : LocallyIntegrableOn f (Ioi 0) volume)
    (hc : Continuous φ) (hs : HasCompactSupport φ)
    (ht : tsupport φ ⊆ Ioi 0) :
    Integrable (fun r => f r * φ r) volume := by
  have hk : IsCompact (tsupport φ) := hs
  have hi := (hf.integrableOn_compact_subset ht hk).mul_continuousOn hc.continuousOn hk
  rw [← integrable_indicator_iff hk.measurableSet] at hi
  refine hi.congr (Filter.Eventually.of_forall fun r => ?_)
  by_cases hr : r ∈ tsupport φ
  · rw [indicator_of_mem hr]
  · rw [indicator_of_notMem hr]
    change 0 = f r * φ r
    rw [image_eq_zero_of_notMem_tsupport hr,mul_zero]

private theorem test_integral_full (f φ : ℝ → ℝ)
    (hs : tsupport φ ⊆ Ioi (0:ℝ)) :
    (∫ r, f r*φ r ∂halfLineMeasure) = ∫ r, f r*φ r := by
  exact setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ioi 0)
    (fun r hr => by rw [image_eq_zero_of_notMem_tsupport (fun h => hr (hs h)),mul_zero])

/-- Reverse implication on the actual Green regularity class. No
pointwise smoothness of the source or second derivative is required. -/
theorem halfLine_weak_second_derivative_iff (h g : ℝ → ℝ)
    (hd : DifferentiableOn ℝ h (Ioi 0))
    (hac : ∀ a b : ℝ, 0 < a → a ≤ b →
      AbsolutelyContinuousOnInterval (deriv h) a b)
    (hg : LocallyIntegrableOn g (Ioi 0) volume) :
    (∀ᵐ r ∂halfLineMeasure, deriv (deriv h) r = -g r) ↔
    (∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      tsupport φ ⊆ Ioi 0 →
      -(∫ r, h r * deriv (deriv φ) r ∂halfLineMeasure) =
        ∫ r, g r * φ r ∂halfLineMeasure) := by
  constructor
  · exact halfLine_weak_second_derivative_all_tests h g hd hac
  · intro hw
    let k : ℝ → ℝ := fun r => -deriv (deriv h) r
    have hk : LocallyIntegrableOn k (Ioi 0) volume :=
      (second_deriv_locallyIntegrable h hac).neg
    have hweak := halfLine_weak_second_derivative_all_tests h k hd hac
      (Filter.Eventually.of_forall fun r => by simp [k])
    have hz : ∀ᵐ r ∂(volume : Measure ℝ), r ∈ Ioi (0:ℝ) → (k-g) r = 0 := by
      apply isOpen_Ioi.ae_eq_zero_of_integral_contDiff_smul_eq_zero (hk.sub hg)
      intro φ hφ hc hs
      have h1 := hw φ hφ hc hs
      have h2 := hweak φ hφ hc hs
      rw [test_integral_full g φ hs] at h1
      rw [test_integral_full k φ hs] at h2
      have ik := test_product_integrable k φ hk hφ.continuous hc hs
      have ig := test_product_integrable g φ hg hφ.continuous hc hs
      have he : (fun r => φ r • (k-g) r) =
          (fun r => k r*φ r-g r*φ r) := by
        funext r
        simp only [Pi.sub_apply,smul_eq_mul]
        ring
      rw [he,integral_sub ik ig]
      linarith
    have hz' := (ae_restrict_iff' measurableSet_Ioi).2 hz
    filter_upwards [hz'] with r hr
    change -deriv (deriv h) r-g r = 0 at hr
    linarith

theorem actual_channel_weak_iff (ch : HartreeChannel) (h F : ℝ → ℝ)
    (hd : DifferentiableOn ℝ h (Ioi 0))
    (hac : ∀ a b : ℝ, 0 < a → a ≤ b →
      AbsolutelyContinuousOnInterval (deriv h) a b)
    (hg : LocallyIntegrableOn (channelPoissonSource ch h F) (Ioi 0) volume) :
    (channelApply ch h =ᵐ[halfLineMeasure] F) ↔
    (∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      tsupport φ ⊆ Ioi 0 →
      -(∫ r, h r * deriv (deriv φ) r ∂halfLineMeasure) =
        ∫ r, channelPoissonSource ch h F r * φ r ∂halfLineMeasure) := by
  constructor
  · exact actual_channel_weak_all_tests ch h F hd hac
  · intro hw
    have he := (halfLine_weak_second_derivative_iff h
      (channelPoissonSource ch h F) hd hac hg).2 hw
    filter_upwards [he] with r hr
    cases ch
    · change deriv (deriv h) r = -(F r+potential r*h r) at hr
      change -deriv (deriv h) r-potential r*h r = F r
      linarith
    · change deriv (deriv h) r = -(F r+3*potential r*h r+nonlocalApply h r) at hr
      change hPlusApply h r = F r
      rw [hPlusApply_eq_local_sub_nonlocal]
      unfold hPlusLocalApply
      linarith

#print axioms second_deriv_locallyIntegrable
#print axioms halfLine_weak_second_derivative_iff
#print axioms actual_channel_weak_iff
end HBL.V7.DirichletWeakSecondDerivative
