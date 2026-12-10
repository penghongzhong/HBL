import HBL.V7.Original48Center
import HBL.V7.Original48Threshold

/-! Sufficient conditions for the diagonal evolution bounds used in
the weighted Green construction. -/
noncomputable section
open Real Matrix
namespace HBL.V7.Item48
open Original39

variable {S μ e₀ K A B s t : ℝ}
variable {X Y : Type*} [NormedAddCommGroup X] [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
variable {c : ℝ → ℝ} {U : ℝ → ℝ → X → X} {T : ℝ → ℝ → Pair → Pair}
variable {P N : ℝ → ℝ → ℝ → ℝ}

/-- The center and threshold use the same exponent; the two scalar
channels use opposite time orientations. -/
theorem original48_corrected (hS : 0 < S) (hA : 0 < A) (hB : 0 < B) (hK : 1 ≤ K)
    (C : Center Y S μ K A B U) (H : Threshold S μ K c T)
    (p : Channel S (e₀/2) P false) (m : Channel S (e₀/2) N true) :
    ∃ D : ℝ, 0 < D ∧ ∀ s ≥ S, ∀ t ≥ s,
      (∀ x, ‖U s t x‖ ≤ D*(t/s)^μ*‖x‖) ∧
      (∀ x, ‖U t s x‖ ≤ D*(t/s)^μ*‖x‖) ∧
      (∀ x, ‖T s t x‖ ≤ D*(t/s)^μ*‖x‖) ∧
      (∀ x, ‖T t s x‖ ≤ D*(t/s)^μ*‖x‖) ∧
      (∀ x, ‖P s t x‖ ≤ exp (-(e₀/2)*(t-s))*‖x‖) ∧
      (∀ x, ‖N t s x‖ ≤ exp (-(e₀/2)*(t-s))*‖x‖) := by
  let D := max (cost A B K) (zeroCost K)
  refine ⟨D,(cost_pos hA hB hK).trans_le (le_max_left _ _),?_⟩
  intro s hs t ht
  have hc := center_rates hS hA hB hK C hs ht
  have he := threshold_rates hS hK H hs ht
  have hst := div_pos (hS.trans_le (hs.trans ht)) (hS.trans_le hs)
  have widen {a b : ℝ} (ha : a ≤ D) (hb : 0 ≤ b) :
      a*(t/s)^μ*b ≤ D*(t/s)^μ*b :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ha (rpow_pos_of_pos hst μ).le) hb
  exact ⟨fun x => (hc.1 x).trans (widen (le_max_left _ _) (norm_nonneg _)),
    fun x => (hc.2 x).trans (widen (le_max_left _ _) (norm_nonneg _)),
    fun x => (he.1 x).trans (widen (le_max_right _ _) (norm_nonneg _)),
    fun x => (he.2 x).trans (widen (le_max_right _ _) (norm_nonneg _)),
    channel_rates p m hs ht⟩

def rotated (c : ℝ → ℝ) (T : ℝ → ℝ → Pair → Pair) (s t : ℝ) (x : Pair) : Pair :=
  fundamental c t s *ᵥ T s t x

/-- Exact factorization of the perturbed threshold by the rotation of
item 39. Its inverse is uniformly bounded with the same constant. -/
theorem rotation_factor (hc : Continuous c) (hS : 0 < S) (hK : 1 ≤ K)
    (H : Threshold S μ K c T) :
    ∃ D : ℝ, 0 < D ∧
      (∀ u v x, ‖fundamental c u v *ᵥ x‖ ≤ D*‖x‖) ∧
      (∀ u v x, T u v x = fundamental c u v *ᵥ rotated c T u v x) ∧
      ∀ s ≥ S, ∀ t ≥ s, ∀ x,
        ‖rotated c T s t x‖ ≤ D*zeroCost K*(t/s)^μ*‖x‖ ∧
        ‖rotated c T t s x‖ ≤ D*zeroCost K*(t/s)^μ*‖x‖ := by
  obtain ⟨_,_,_,_,_,_,hr⟩ := original39_slow_zero_block
  obtain ⟨hid,hm,_,L,hL⟩ := hr c hc
  let D := 2*max 1 L
  have hD : 0 < D := by unfold D; positivity
  have hu (u v : ℝ) (x : Pair) : ‖fundamental c u v *ᵥ x‖ ≤ D*‖x‖ := by
    apply (pi_norm_le_iff_of_nonempty _).mpr
    intro i
    have h (j : Fin 2) : ‖fundamental c u v i j * x j‖ ≤ max 1 L * ‖x‖ := by
      rw [norm_mul, Real.norm_eq_abs (fundamental c u v i j)]
      exact mul_le_mul ((hL u v i j).trans (le_max_right _ _))
        (norm_le_pi_norm x j) (norm_nonneg _) ((show (0:ℝ) ≤ 1 by norm_num).trans (le_max_left _ _))
    simp only [mulVec,dotProduct, Fin.sum_univ_two]
    refine (norm_add_le _ _).trans ((add_le_add (h 0) (h 1)).trans ?_)
    unfold D
    exact le_of_eq (by ring)
  refine ⟨D,hD,hu,?_,?_⟩
  · intro u v x
    rw [rotated,mulVec_mulVec,hm,hid,one_mulVec]
  · intro s hs t ht x
    have hz := threshold_rates hS hK H hs ht
    constructor
    · refine (hu t s (T s t x)).trans
        ((mul_le_mul_of_nonneg_left (hz.1 x) hD.le).trans ?_)
      exact le_of_eq (by ring)
    · refine (hu s t (T t s x)).trans
        ((mul_le_mul_of_nonneg_left (hz.2 x) hD.le).trans ?_)
      exact le_of_eq (by ring)

#print axioms original48_corrected
#print axioms rotation_factor
end HBL.V7.Item48
