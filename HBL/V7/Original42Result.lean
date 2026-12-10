module
public import HBL.V7.Original42Radial

/-! The finite expansion and a concrete obstruction to a universal weight lattice. -/
@[expose] public section
noncomputable section
open Complex MeasureTheory
namespace HBL.V7.Item42
variable {d : Direction} {H r w : ℝ} {J M : ℕ} {a : Row} {b g : ℕ → Row}

theorem original42_corrected (h : Data d H r J M a b g) (hw : 0 < w) :
    w^(J+1) *
      ‖coef d H 0 (row r a) w - moments d H r w M a -
        wave d 0 w (r^2)*expansion d (r^2) w J b‖ ≤
      cost d H (r^2) J b + ∫ u in (0:ℝ)..H, ‖g (J+1) u‖ := by
  rw [h.split,add_sub_cancel_left,← mul_sub, norm_mul,norm_wave,one_mul,
    add_sub_right_comm]
  apply (mul_le_mul_of_nonneg_left (norm_add_le _ _) (by positivity : 0 ≤ w^(J+1))).trans
  rw [mul_add]
  exact add_le_add (h.diag.estimate hw)
    (h.regular.estimate d (r^2) (h.diag.pos.trans h.diag.interior).le hw.le)

theorem principal (h : Data d H r J M a b g) {k τ : ℝ} (hk : k ≠ 0) (_ht : 0 < τ) :
    ((Real.pi/r : ℝ):ℂ) * expansion d (r^2) (|k|/(4*τ)) 1 b =
      (((4*Real.pi^2*τ)/(|k| * r) : ℝ):ℂ)*a (r^2) := by
  have hr := h.pos.ne'
  have ha := abs_ne_zero.mpr hk
  simp only [expansion,localSum,Finset.sum_range_one,h.value,pow_zero,one_mul,
    Nat.zero_add,pow_one]
  push_cast
  field_simp

theorem endpoint_weight (q n : ℕ) (ν : ℝ) (m : ℕ) :
    (2*ν*q + n + 2*m + 3)/2 = ν*q + ((n + 2*m + 3 : ℕ):ℝ)/2 := by
  push_cast
  ring

theorem outside_lattice (q n : ℕ) :
    ((1/2:ℝ) + 3)/2 ≠ 2*(q:ℝ) + n/2 := by
  intro h
  have e : (7:ℝ) = ↑(8*q+2*n : ℕ) := by push_cast; linarith
  have e' : 7 = 8*q+2*n := by exact_mod_cast e
  omega

#print axioms original42_corrected
#print axioms principal
#print axioms endpoint_weight
#print axioms outside_lattice
end HBL.V7.Item42
