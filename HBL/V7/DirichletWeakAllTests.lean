import HBL.V7.DirichletWeakSecondDerivative
import Mathlib.Topology.Order.Compact

noncomputable section
open MeasureTheory Set Filter
open scoped ContDiff Topology
namespace HBL.V7.DirichletWeakSecondDerivative
open HBL.Modulation.AffineTail

/-- Every compactly supported test in the open half-line admits a
strictly positive finite interval containing its entire support. -/
theorem compact_positive_test_envelope (φ : ℝ → ℝ)
    (hc : HasCompactSupport φ) (hs : tsupport φ ⊆ Ioi (0:ℝ)) :
    ∃ a b : ℝ, 0 < a ∧ a ≤ b ∧ tsupport φ ⊆ Ioo a b := by
  by_cases hne : (tsupport φ).Nonempty
  · obtain ⟨l,hl⟩ := (show IsCompact (tsupport φ) from hc).exists_isLeast hne
    obtain ⟨u,hu⟩ := (show IsCompact (tsupport φ) from hc).exists_isGreatest hne
    have hpos : 0 < l := hs hl.1
    have hlu : l ≤ u := hl.2 hu.1
    refine ⟨l/2,u+1,by linarith,by linarith,?_⟩
    intro r hr
    have h1 := hl.2 hr
    have h2 := hu.2 hr
    exact ⟨by linarith,by linarith⟩
  · refine ⟨1,2,by norm_num,by norm_num,?_⟩
    intro r hr
    exact (hne ⟨r,hr⟩).elim

theorem halfLine_weak_second_derivative_all_tests (h g : ℝ → ℝ)
    (hd : DifferentiableOn ℝ h (Ioi 0))
    (hac : ∀ a b : ℝ, 0 < a → a ≤ b →
      AbsolutelyContinuousOnInterval (deriv h) a b)
    (hode : ∀ᵐ r ∂halfLineMeasure, deriv (deriv h) r = -g r) :
    ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      tsupport φ ⊆ Ioi 0 →
      -(∫ r, h r * deriv (deriv φ) r ∂halfLineMeasure) =
        ∫ r, g r * φ r ∂halfLineMeasure := by
  intro φ hφ hc hs
  obtain ⟨a,b,ha,hab,hSupp⟩ := compact_positive_test_envelope φ hc hs
  exact halfLine_weak_second_derivative_on_support h g φ a b ha hab hd
    (hac a b ha hab) hode hφ hSupp

/-- The actual lower-order terms in both half-line Hartree channels. -/
def channelPoissonSource (ch : HartreeChannel) (h F : ℝ → ℝ) (r : ℝ) : ℝ :=
  match ch with
  | .minus => F r + potential r * h r
  | .plus => F r + 3 * potential r * h r + nonlocalApply h r

theorem actual_channel_weak_all_tests (ch : HartreeChannel) (h F : ℝ → ℝ)
    (hd : DifferentiableOn ℝ h (Ioi 0))
    (hac : ∀ a b : ℝ, 0 < a → a ≤ b →
      AbsolutelyContinuousOnInterval (deriv h) a b)
    (he : ∀ᵐ r ∂halfLineMeasure, channelApply ch h r = F r) :
    ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      tsupport φ ⊆ Ioi 0 →
      -(∫ r, h r * deriv (deriv φ) r ∂halfLineMeasure) =
        ∫ r, channelPoissonSource ch h F r * φ r ∂halfLineMeasure := by
  have hode : ∀ᵐ r ∂halfLineMeasure,
      deriv (deriv h) r = -channelPoissonSource ch h F r := by
    filter_upwards [he] with r hr
    cases ch
    · change -deriv (deriv h) r - potential r * h r = F r at hr
      change deriv (deriv h) r = -(F r + potential r * h r)
      linarith
    · change hPlusApply h r = F r at hr
      rw [hPlusApply_eq_local_sub_nonlocal] at hr
      unfold hPlusLocalApply at hr
      change deriv (deriv h) r = -(F r + 3 * potential r * h r + nonlocalApply h r)
      linarith
  exact halfLine_weak_second_derivative_all_tests h (channelPoissonSource ch h F)
    hd hac hode

#print axioms compact_positive_test_envelope
#print axioms halfLine_weak_second_derivative_all_tests
#print axioms actual_channel_weak_all_tests
end HBL.V7.DirichletWeakSecondDerivative
