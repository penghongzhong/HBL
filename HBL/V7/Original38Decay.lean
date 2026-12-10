module
public import HBL.V7.Original38Monopole

/-! The loss R² on a growing interval matters for the power of s.
Only a scalar envelope, not a full operator bound, is concluded. -/
@[expose] public section
noncomputable section
open MeasureTheory Set
namespace HBL.V7.Original38

theorem moving_loss {ν s : ℝ} (hν : 1 < ν) (hs : 1 ≤ s) :
    lengthScale ν s ^ 3 * innerRadius s ^ 2 =
      ((2*ν)^(-exponent ν))^3 * s ^ (-1-3/(4*ν)) := by
  have hp := zero_lt_one.trans_le hs
  rw [length_factor hν hp, mul_pow, mul_assoc]
  unfold innerRadius
  rw [← Real.rpow_mul_natCast hp.le, ← Real.rpow_mul_natCast hp.le,
    ← Real.rpow_add hp]
  have he : -exponent ν * (↑(3:ℕ):ℝ) + 1/4 * (↑(2:ℕ):ℝ) = -1-3/(4*ν) := by
    rw [(exponent_range hν).1]
    push_cast
    ring
  rw [he]

/-- On the moving interval the same integrable envelope works for the
error and the first two ordinary derivatives, with different constants. -/
theorem moving_envelope {ν θ M : ℝ} (hν : 1 < ν) (ht : 0 < θ) (hM : 0 ≤ M)
    {z : ℝ → ℝ → ℂ}
    (hi : ∀ s ≥ 256, IntegrableOn (fourth (z s)) (Ioi (exteriorRadius ν θ s)))
    (hg : ∀ s ≥ 256, ∀ ρ ∈ Ioo 0 (exteriorRadius ν θ s), z s ρ = 0)
    (hm : ∀ s ≥ 256, moment2 (z s) ≤ M) (j : ℕ) (hj : j ≤ 2) :
    ∃ C : ℝ, 0 ≤ C ∧ IntegrableOn (fun s : ℝ => C*s^(-1-3/(4*ν))) (Ioi 256) ∧
      ∀ s ≥ 256, ∀ R ∈ Icc 0 (innerRadius s),
        ‖iteratedDeriv j (error (lengthScale ν s) (z s)) R‖ ≤ C*s^(-1-3/(4*ν)) := by
  have hv : 0 < ν := by linarith
  have ht' : -1-3/(4*ν) < -1 := sub_lt_self _ (by positivity)
  let B := ((2*ν)^(-exponent ν))^3
  let C := derivativeConstant j * M * B
  have hc : 0 < derivativeConstant j := by
    unfold derivativeConstant
    exact div_pos (Original32.errorConstant_pos 0 j) (by positivity)
  refine ⟨C,by unfold C B; positivity,
    (integrableOn_Ioi_rpow_of_lt ht' (by norm_num : (0:ℝ) < 256)).const_mul C,?_⟩
  intro s hs R hr
  obtain ⟨hL,_,_,_,_,_,_,_,_,_,h⟩ :=
    (original38_exterior_monopole hν ht).2.1 s hs (z s) (hi s hs) (hg s hs)
  have hs' : 1 ≤ s := by linarith
  have ha : 1 ≤ innerRadius s := Real.one_le_rpow hs' (by norm_num)
  have hr' : R^(2-j) ≤ innerRadius s ^ 2 :=
    (pow_le_pow_left₀ hr.1 hr.2 _).trans (pow_le_pow_right₀ ha (Nat.sub_le _ _))
  have hR := hr.1
  apply ((h R hr).2.2.2.1 j hj).trans
  calc
    _ ≤ derivativeConstant j * lengthScale ν s^3 * R^(2-j) * M :=
      mul_le_mul_of_nonneg_left (hm s hs) (by positivity)
    _ ≤ derivativeConstant j * lengthScale ν s^3 * innerRadius s^2 * M :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hr' (by positivity)) hM
    _ = derivativeConstant j * M * (lengthScale ν s^3 * innerRadius s^2) := by ring
    _ = _ := by rw [moving_loss hν hs']; unfold C B; ring

#print axioms moving_loss
#print axioms moving_envelope
end HBL.V7.Original38
