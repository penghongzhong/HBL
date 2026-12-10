module
public import HBL.V7.Original42Pole
public import HBL.V7.Original42Iterate

/-! Recovering the local oscillatory coefficients from ordinary Fourier integrals. -/
@[expose] public section
noncomputable section
open Complex MeasureTheory Set Filter
namespace HBL.V7.Item42
variable {d : Direction} {x H w : ℝ} {b : ℕ → Row} {J : ℕ}

structure Diagonal (d : Direction) (H x : ℝ) (J : ℕ) (b : ℕ → Row)
    : Prop extends Jet H (J+1) b where
  pos : 0 < x
  interior : x < H
  logInt : ∀ j ≤ J+1, IntervalIntegrable (logRow x (b j)) volume 0 H
  integrable : ∀ j ≤ J, IntegrableOn (coef d H x (b j)) (Ioi 0)
  calibration : ∀ j ≤ J, coef d H x (logRow x (b (j+1))) 0 =
    d.p * (Real.pi * b j x - ∫ t in Ioi (0:ℝ), coef d H x (b j) t)

def mass (d : Direction) (H x : ℝ) (J : ℕ) (b : ℕ → Row) : ℝ :=
  ∫ t in Ioi (0:ℝ), ‖coef d H x (b J) t‖

theorem Diagonal.tail (h : Diagonal d H x J b) (hw : 0 < w) {j : ℕ} (hj : j ≤ J) :
    w^(J-j) * ‖∫ t in Ioi w, coef d H x (b j) t‖ ≤ mass d H x J b := by
  have hs := Ioi_subset_Ioi hw.le
  have hJ : IntegrableOn (fun t => ‖coef d H x (b J) t‖) (Ioi 0) := (h.integrable J le_rfl).norm
  have h1 := (h.integrable j hj).mono_set hs
  apply (mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _)
    (by positivity : 0 ≤ w^(J-j))).trans
  rw [← integral_const_mul]
  apply (integral_mono_ae (h1.norm.const_mul _) (hJ.mono_set hs) ?_).trans
    (setIntegral_mono_set hJ (Eventually.of_forall fun t => norm_nonneg _)
      (Eventually.of_forall fun _ ht => hs ht))
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have hwt : w < t := ht
  have h0 := (hw.trans hwt).le
  rw [h.toJet.size d x (show j ≤ J+1 by omega) h0,
      h.toJet.size d x (show J ≤ J+1 by omega) h0,← mul_assoc]
  have hab : w^(J-j) ≤ t^(J-j) := by gcongr
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  exact (mul_le_mul_of_nonneg_right hab (pow_nonneg h0 j)).trans_eq
    (by rw [← pow_add, Nat.sub_add_cancel hj])

def cost (d : Direction) (H x : ℝ) (J : ℕ) (b : ℕ → Row) :=
  ((J:ℝ)+1)*mass d H x J b + ‖(Real.pi:ℂ)*b J x‖ +
    ∫ u in (0:ℝ)..H, ‖logRow x (b (J+1)) u‖

def expansion (d : Direction) (x w : ℝ) (J : ℕ) (b : ℕ → Row) :=
  localSum (-(d.p)⁻¹) w (fun j => (Real.pi:ℂ) * b j x) J

theorem Diagonal.estimate (h : Diagonal d H x J b) (hw : 0 < w) :
    w^(J+1) * ‖coef d H x (logRow x (b 0)) w - expansion d x w J b‖ ≤ cost d H x J b := by
  let F (j : ℕ) := coef d H x (logRow x (b j)) w
  let E (j : ℕ) := ∫ t in Ioi w, coef d H x (b j) t
  have hp : d.p ≠ 0 := norm_ne_zero_iff.mp (by rw [d.unit]; norm_num)
  have a (j : ℕ) (hj : j ≤ J) :
      (w:ℂ)*F j = (Real.pi:ℂ)*b j x - E j + -d.p⁻¹ * F (j+1) := by
    have d' (u : ℝ) (hu : u ∈ Ioo 0 H) : HasDerivAt (b j) (b (j+1) u) u := by
      apply h.deriv j (by omega)
      rwa [min_eq_left (h.pos.trans h.interior).le,max_eq_right (h.pos.trans h.interior).le]
    have hi := projection d h.pos h.interior (h.cont j (by omega)) (h.ends j (by omega))
      d' (h.logInt j (by omega)) (h.logInt (j+1) (by omega)) (h.integrable j hj)
      (h.calibration j hj) hw.le
    unfold combination at hi
    unfold F E
    apply mul_left_cancel₀ hp
    rw [mul_add, ← mul_assoc d.p (-d.p⁻¹), mul_neg, mul_inv_cancel₀ hp]
    linear_combination hi
  have hi := iterate (a := fun j => (Real.pi:ℂ)*b j x)
    (by rw [norm_neg,norm_inv,d.unit,inv_one]) hw a (fun _ hj => h.tail hw hj)
  exact hi.trans (add_le_add le_rfl (coef_bound d x (h.pos.trans h.interior).le _ _))

#print axioms Diagonal.tail
#print axioms Diagonal.estimate
end HBL.V7.Item42
