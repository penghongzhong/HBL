import HBL.TypeIIDynamicSelection.MovingPhaseTimeSource
import HBL.TypeIIDynamicSelection.FullPhaseHessianVariation
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-! Finite total variation of the full first phase Hessian on the actual
growing cutoff, with a uniform tail and without prescribing a scale law. -/

noncomputable section
namespace HBL.TypeIIDynamicSelection.MovingPhaseVariation
open HBL.Modulation MovingPhaseCorePotential FullPhaseHessian MovingPhaseTimeSource

private theorem bounds :
    ∃ K : ℝ, 0 < K ∧ ∀ (R b : ℝ → ℝ) (S B δ : ℝ), 0 < S → 0 ≤ B → 0 < δ →
      (∀ s, S ≤ s → 1 ≤ R s ∧ R s^2 ≤ s^(1-δ)) →
      (∀ s, S ≤ s → DifferentiableAt ℝ R s ∧ DifferentiableAt ℝ b s ∧
        |deriv b s| + |b s| * |deriv R s| / R s ≤ B / s^2) →
      (∀ (h : ℝ → ℂ), Continuous h → HasCompactSupport h → ∀ E : ℝ, 0 ≤ E →
      (∀ x, 0 < x → ‖h x‖ ≤ E * bubble x) → ∀ r : ℝ, 0 < r →
      ∀ (t : ℕ → ℝ), Monotone t → S ≤ t 0 → ∀ n : ℕ,
      ∑ j ∈ Finset.range n,
        ‖firstVariation (fun x => b (t (j+1)) * core (R (t (j+1))) x) h r -
          firstVariation (fun x => b (t j) * core (R (t j)) x) h r‖ ≤
        (30 * K * B / δ) * (t 0)^(-δ) * E * bubble r^5) ∧
      (∀ (h : ℕ → ℝ → ℂ), (∀ j, Continuous (h j)) → (∀ j, HasCompactSupport (h j)) →
      (∀ j x, 0 < x → ‖h j x‖ ≤ bubble x) → ∀ r : ℕ → ℝ, (∀ j, 0 < r j) →
      ∀ (t : ℕ → ℝ), Monotone t → S ≤ t 0 → ∀ n : ℕ,
      ∑ j ∈ Finset.range n,
        ‖firstVariation (fun x => b (t (j+1)) * core (R (t (j+1))) x) (h j) (r j) -
          firstVariation (fun x => b (t j) * core (R (t j)) x) (h j) (r j)‖ / bubble (r j)^5 ≤
        (30 * K * B / δ) * (t 0)^(-δ)) := by
  obtain ⟨K,hK,hm⟩ := moving_phase_core_material_bound
  refine ⟨K,hK,?_⟩
  intro R b S B δ hS hB hδ hrad hvel
  let P := fun s x => b s * core (R s) x
  let V := fun s x => deriv (fun u => P u x) s
  let A := fun s : ℝ => -(K*B/δ) * s^(-δ)
  let a := fun s : ℝ => (K*B) * s^(-δ-1)
  have ha (s : ℝ) (hs : S ≤ s) : HasDerivAt A (a s) s := by
    have hpow := Real.hasDerivAt_rpow_const (p := -δ) (Or.inl (hS.trans_le hs).ne')
    apply (hpow.const_mul (-(K*B/δ))).congr_deriv
    calc
      _ = (K*B/δ * δ) * s^(-δ-1) := by ring
      _ = a s := by rw [div_mul_cancel₀ _ hδ.ne']
  have hp (s : ℝ) (hs : S ≤ s) (x : ℝ) (hx : 0 < x) : HasDerivAt (fun u => P u x) (V s x) s := by
    have hR0 : 0 < R s := zero_lt_one.trans_le (hrad s hs).1
    obtain ⟨hR', hb', _⟩ := hvel s hs
    exact (moving_phase_core_hasDerivAt R b s x _ _ hx hR0 hR'.hasDerivAt hb'.hasDerivAt).differentiableAt.hasDerivAt
  have hv (s : ℝ) (hs : S ≤ s) (x : ℝ) (hx : 0 < x) : |V s x| ≤ a s*bubble x := by
    have hs0 := hS.trans_le hs
    have hw : 0 ≤ bubble x := by unfold bubble; positivity
    have hR0 : 0 < R s := zero_lt_one.trans_le (hrad s hs).1
    obtain ⟨hR',hb',hbud⟩ := hvel s hs
    have h1 := hm R b s x _ _ hx (hrad s hs).1 hR'.hasDerivAt hb'.hasDerivAt
    have h2 : s^(1-δ) / s^2 = s^(-δ-1) := by
      rw [show s^2 = s^(2:ℝ) by exact (Real.rpow_natCast s 2).symm, ← Real.rpow_sub hs0]
      congr 1
      ring
    apply h1.trans
    apply mul_le_mul_of_nonneg_right _ hw
    calc
      _ ≤ (K * s^(1-δ)) * (B / s^2) := mul_le_mul
        (mul_le_mul_of_nonneg_left (hrad s hs).2 hK.le) hbud (by positivity) (by positivity)
      _ = (K*B) * (s^(1-δ) / s^2) := by ring
      _ = a s := by rw [h2]
  have hsp (s : ℝ) (_hs : S ≤ s) : Continuous (P s) :=
    continuous_const.mul (core_continuous (R s))
  have hend (t : ℕ → ℝ) (mt : Monotone t) (ht : S ≤ t 0) (n : ℕ) :
      30*(A (t n)-A (t 0)) ≤ (30*K*B/δ)*(t 0)^(-δ) := by
    have hs0 := hS.trans_le (ht.trans (mt (Nat.zero_le n)))
    have hlow : 0 ≤ K*B/δ * (t n)^(-δ) := by positivity
    have hdif : A (t n) - A (t 0) ≤ (K*B/δ)*(t 0)^(-δ) := by
      dsimp [A]
      linarith only [hlow]
    exact (mul_le_mul_of_nonneg_left hdif (by norm_num : (0:ℝ) ≤ 30)).trans_eq (by ring)
  constructor
  · intro h hh sh E hE hbd r hr t mt ht n
    have hw : 0 ≤ bubble r ^ 5 := by unfold bubble; positivity
    exact (FullPhaseHessianVariation.partition_variation P V A a S hsp hp ha hv
      h hh sh E hE hbd r hr t mt ht n).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hend t mt ht n) hE) hw)
  · intro h hh sh hbd r hr t mt ht n
    exact (FullPhaseHessianVariation.partition_variation_unit_probes P V A a S hsp hp ha hv
      h hh sh hbd r hr t mt ht n).trans (hend t mt ht n)

/-- All ordered partitions starting at t(0) obey the same vanishing tail.
The radius may vary arbitrarily under the displayed instantaneous estimates;
in particular R=s^rho costs delta = 1-2*rho, for 0 ≤ rho < 1/2. -/
theorem moving_full_phase_hessian_partition_tail :
    ∃ K : ℝ, 0 < K ∧ ∀ (R b : ℝ → ℝ) (S B δ : ℝ), 0 < S → 0 ≤ B → 0 < δ →
      (∀ s, S ≤ s → 1 ≤ R s ∧ R s^2 ≤ s^(1-δ)) →
      (∀ s, S ≤ s → DifferentiableAt ℝ R s ∧ DifferentiableAt ℝ b s ∧
        |deriv b s| + |b s| * |deriv R s| / R s ≤ B / s^2) →
      ∀ (h : ℝ → ℂ), Continuous h → HasCompactSupport h → ∀ E : ℝ, 0 ≤ E →
      (∀ x, 0 < x → ‖h x‖ ≤ E * bubble x) → ∀ r : ℝ, 0 < r →
      ∀ (t : ℕ → ℝ), Monotone t → S ≤ t 0 → ∀ n : ℕ,
      ∑ j ∈ Finset.range n,
        ‖firstVariation (fun x => b (t (j+1)) * core (R (t (j+1))) x) h r -
          firstVariation (fun x => b (t j) * core (R (t j)) x) h r‖ ≤
        (30 * K * B / δ) * (t 0)^(-δ) * E * bubble r^5 := by
  obtain ⟨K,hK,h⟩ := bounds
  exact ⟨K,hK,fun R b S B δ hS hB hδ hrad hvel => (h R b S B δ hS hB hδ hrad hvel).1⟩

/-- Each time increment may use a different weighted unit input and a different
positive observation radius. This bounds the weighted operator variation
uniformly on all partitions with the same starting time. -/
theorem moving_phase_hessian_unit_probe_variation_tail :
    ∃ K : ℝ, 0 < K ∧ ∀ (R b : ℝ → ℝ) (S B δ : ℝ), 0 < S → 0 ≤ B → 0 < δ →
      (∀ s, S ≤ s → 1 ≤ R s ∧ R s^2 ≤ s^(1-δ)) →
      (∀ s, S ≤ s → DifferentiableAt ℝ R s ∧ DifferentiableAt ℝ b s ∧
        |deriv b s| + |b s| * |deriv R s| / R s ≤ B / s^2) →
      ∀ (h : ℕ → ℝ → ℂ), (∀ j, Continuous (h j)) → (∀ j, HasCompactSupport (h j)) →
      (∀ j x, 0 < x → ‖h j x‖ ≤ bubble x) → ∀ r : ℕ → ℝ, (∀ j, 0 < r j) →
      ∀ (t : ℕ → ℝ), Monotone t → S ≤ t 0 → ∀ n : ℕ,
      ∑ j ∈ Finset.range n,
        ‖firstVariation (fun x => b (t (j+1)) * core (R (t (j+1))) x) (h j) (r j) -
          firstVariation (fun x => b (t j) * core (R (t j)) x) (h j) (r j)‖ / bubble (r j)^5 ≤
        (30 * K * B / δ) * (t 0)^(-δ) := by
  obtain ⟨K,hK,h⟩ := bounds
  exact ⟨K,hK,fun R b S B δ hS hB hδ hrad hvel => (h R b S B δ hS hB hδ hrad hvel).2⟩

#print axioms moving_full_phase_hessian_partition_tail
#print axioms moving_phase_hessian_unit_probe_variation_tail
end HBL.TypeIIDynamicSelection.MovingPhaseVariation
