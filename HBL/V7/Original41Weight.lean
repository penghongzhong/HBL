module
public import HBL.V7.Original41Polynomial

/-! Pointwise estimates in the exact time weights used at the final step.
The hypotheses are uniform ball bounds and contain no smallness of the derivative. -/
@[expose] public section
noncomputable section
namespace HBL.V7.Item41.Factors
variable {E D F P : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup P] [NormedSpace ℝ P]
  (A : Factors E D F P)

theorem weight_split {s m : ℝ} (hs : 0 < s) (x y C : ℝ) :
    s^(m+1)*(C*x*y) = C*s^(1-m)*(s^m*x)*(s^m*y) := by
  calc
    _ = C*s^((1-m+m)+m)*x*y := by rw [show 1-m+m+m = m+1 by ring]; ring
    _ = _ := by rw [Real.rpow_add hs,Real.rpow_add hs]; ring

/-- The initial weight S^m controls the sum of the two radii. -/
theorem weighted_remainder (M : ℝ) (hM : 0 ≤ M) :
    ∃ C : ℝ, 0 < C ∧ ∀ {s S m a b d : ℝ}, 0 < S → S ≤ s → 1 ≤ m → a+b ≤ S^m →
      ∀ v q p : E, ‖v‖ ≤ M → s^m*‖q‖ ≤ a → s^m*‖p‖ ≤ b → s^m*‖q-p‖ ≤ d →
        s^(m+1)*‖A.Q v q‖ ≤ C*S^(1-m)*a^2 ∧
        s^(m+1)*‖A.Q v q - A.Q v p‖ ≤ C*S^(1-m)*(a+b)*d := by
  obtain ⟨_,_,C,hC,h⟩ := A.polynomial_remainder M hM
  refine ⟨C,hC,?_⟩
  intro s S m a b d hS hSs hm hab v q p hv hq hp hd
  have hs := hS.trans_le hSs
  have hu : s^m * (‖q‖ + ‖p‖) ≤ a+b := by rw [mul_add]; exact add_le_add hq hp
  have hvu : ‖q‖ + ‖p‖ ≤ 1 := by
    apply le_of_mul_le_mul_left _ (Real.rpow_pos_of_pos hs m)
    rw [mul_one]
    exact (hu.trans hab).trans (Real.rpow_le_rpow hS.le hSs (by linarith))
  have hdec : s^(1-m) ≤ S^(1-m) :=
    Real.rpow_le_rpow_of_nonpos hS hSs (by linarith)
  obtain ⟨h1,h2⟩ := h v q p hv hvu
  constructor
  · calc
      _ ≤ s^(m+1)*(C*‖q‖^2) := by gcongr
      _ = C*s^(1-m)*(s^m*‖q‖)^2 := by
        rw [pow_two,pow_two,← mul_assoc C,weight_split hs]; ring
      _ ≤ _ := by gcongr
  · calc
      _ ≤ s^(m+1)*(C*(‖q‖+‖p‖)*‖q-p‖) := by gcongr
      _ = C*s^(1-m)*(s^m*(‖q‖+‖p‖))*(s^m*‖q-p‖) := weight_split hs _ _ _
      _ ≤ _ := by
        have ha0 : 0 ≤ a := le_trans (by positivity) hq
        have hb0 : 0 ≤ b := le_trans (by positivity) hp
        have hd0 : 0 ≤ d := le_trans (by positivity) hd
        gcongr

#print axioms weighted_remainder
end HBL.V7.Item41.Factors
