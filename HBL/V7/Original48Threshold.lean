import HBL.V7.Original48Quadratic
import HBL.V7.Original39SlowZeroBlock

/-! The actual two threshold coefficients from item 39 appear in both
the flow equation and the symmetrizer. Cancellation is exact even if
the time-dependent scalar is not integrable at infinity. -/
noncomputable section
open Real Set Matrix
namespace HBL.V7.Item48
open Original39 HBL.Modulation.AffineTail

abbrev Pair := Fin 2 → ℝ
def ell (x : Pair) : ℝ := aPlus * (x 0)^2 + aMinus * (x 1)^2
def work0 (x f : Pair) : ℝ := aPlus * x 0 * f 0 + aMinus * x 1 * f 1

theorem ell_comparison (x : Pair) :
    min aPlus aMinus * ‖x‖^2 ≤ ell x ∧ ell x ≤ (aPlus+aMinus)*‖x‖^2 := by
  obtain ⟨_,_,hm,hp,_⟩ := original39_slow_zero_block
  have hx (i : Fin 2) : (x i)^2 ≤ ‖x‖^2 := by
    have h := pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm x i) 2
    simpa only [Real.norm_eq_abs, sq_abs] using h
  constructor
  · have hmax : ‖x‖ ≤ max ‖x 0‖ ‖x 1‖ := by
      apply (pi_norm_le_iff_of_nonempty x).mpr
      intro i
      fin_cases i
      · exact le_max_left _ _
      · exact le_max_right _ _
    have h := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) hmax 2) (le_min hp.le hm.le)
    apply h.trans
    rcases le_total ‖x 1‖ ‖x 0‖ with ha|ha
    · rw [max_eq_left ha,Real.norm_eq_abs,sq_abs]
      exact le_add_of_le_of_nonneg
        (mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _)) (by positivity)
    · rw [max_eq_right ha,Real.norm_eq_abs,sq_abs]
      exact le_add_of_nonneg_of_le (by positivity)
        (mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _))
  · rw [add_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left (hx 0) hp.le)
      (mul_le_mul_of_nonneg_left (hx 1) hm.le)

theorem threshold_identity {x : ℝ → Pair} {d u : ℝ} {f : Pair}
    (dx : ∀ i, HasDerivAt (fun v => x v i) (d * (M0 *ᵥ x u) i + f i) u) :
    HasDerivAt (fun v => ell (x v)) (2*work0 (x u) f) u := by
  convert (((dx 0).pow 2).const_mul aPlus).add (((dx 1).pow 2).const_mul aMinus) using 1
  · rfl
  simp [work0,M0,mulVec,dotProduct,Fin.sum_univ_two]
  ring

variable {S μ K s t : ℝ} {c : ℝ → ℝ} {T : ℝ → ℝ → Pair → Pair}

structure Threshold (S μ K : ℝ) (c : ℝ → ℝ) (T : ℝ → ℝ → Pair → Pair) where
  f : ℝ → ℝ → Pair → Pair
  drift : Drift S K
  initial : ∀ τ ≥ S, ∀ x, T τ τ x = x
  ode : ∀ τ ≥ S, ∀ x, ∀ u ≥ S, ∀ i, HasDerivAt (fun v => T v τ x i)
    (hartreeKappa * c u * (M0 *ᵥ T u τ x) i + f u τ x i) u
  form : ∀ τ ≥ S, ∀ x, ∀ u ≥ S,
    |work0 (T u τ x) (f u τ x)| ≤ (μ/u + drift.r u)*ell (T u τ x)

def zeroCost (K : ℝ) : ℝ := cost (min aPlus aMinus) (aPlus+aMinus) K

theorem zeroCost_pos (hK : 1 ≤ K) : 0 < zeroCost K := by
  obtain ⟨_,_,hm,hp,_⟩ := original39_slow_zero_block
  exact cost_pos (lt_min hp hm) (add_pos hp hm) hK

theorem threshold_rates (hS : 0 < S) (hK : 1 ≤ K)
    (H : Threshold S μ K c T) (hs : S ≤ s) (ht : s ≤ t) :
    (∀ x, ‖T s t x‖ ≤ zeroCost K*(t/s)^μ*‖x‖) ∧
    (∀ x, ‖T t s x‖ ≤ zeroCost K*(t/s)^μ*‖x‖) := by
  obtain ⟨_,_,hm,hp,_⟩ := original39_slow_zero_block
  have ht' := hs.trans ht
  have both (τ : ℝ) (hτ : S ≤ τ) (x : Pair) :
      ‖T t τ x‖ ≤ zeroCost K*(t/s)^μ*‖T s τ x‖ ∧
      ‖T s τ x‖ ≤ zeroCost K*(t/s)^μ*‖T t τ x‖ := by
    let W : Quadratic S μ K (min aPlus aMinus) (aPlus+aMinus) (fun u => ‖T u τ x‖) :=
      { E := fun u => ell (T u τ x)
        d := fun u => 2*work0 (T u τ x) (H.f u τ x)
        drift := H.drift
        below := fun u _ => (ell_comparison (T u τ x)).1
        above := fun u _ => (ell_comparison (T u τ x)).2
        diff := fun u hu => threshold_identity (x := fun v => T v τ x) (H.ode τ hτ x u hu)
        control := fun u hu => by
          rw [abs_mul, abs_of_pos (show (0:ℝ) < 2 by norm_num),mul_assoc]
          exact mul_le_mul_of_nonneg_left (H.form τ hτ x u hu) (by norm_num) }
    exact quadratic_rates (fun _ => norm_nonneg _) hS (lt_min hp hm) (add_pos hp hm) hK W hs ht
  constructor
  · intro x
    simpa only [H.initial t ht' x] using (both t ht' x).2
  · intro x
    simpa only [H.initial s hs x] using (both s hs x).1

#print axioms ell_comparison
#print axioms threshold_identity
#print axioms zeroCost_pos
#print axioms threshold_rates
end HBL.V7.Item48
