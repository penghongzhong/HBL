module
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.Calculus.MeanValue

/-! Uniform Taylor bounds from a real derivative tower on the positive half-line. -/
@[expose] public section
noncomputable section
open Set
namespace HBL.V7.Item23

def poly (d : ℕ → ℝ → ℝ) (n : ℕ) (t : ℝ) :=
  ∑ k ∈ Finset.range n, t^k * (d k 0 / k.factorial)

theorem poly_deriv (d : ℕ → ℝ → ℝ) (n : ℕ) (t : ℝ) :
    HasDerivAt (poly d (n+1)) (poly (fun j => d (j+1)) n t) t := by
  have he : poly d (n+1) = fun u : ℝ =>
      (∑ k ∈ Finset.range n, u^(k+1) * (d (k+1) 0 / (k+1).factorial)) + d 0 0 := by
    funext u
    rw [poly, Finset.sum_range_succ']
    simp
  rw [he]
  apply HasDerivAt.add_const
  unfold poly
  apply HasDerivAt.fun_sum
  intro k _
  convert (hasDerivAt_pow (k+1) t).mul_const (d (k+1) 0 / (k+1).factorial) using 1
  rw [Nat.factorial_succ,Nat.cast_mul,Nat.add_sub_cancel]
  have hp : ((k+1:ℕ) : ℝ) ≠ 0 := by positivity
  field_simp

theorem positive_taylor (n : ℕ) {d : ℕ → ℝ → ℝ}
    (hd : ∀ j, ∀ t : ℝ, 0 ≤ t → HasDerivAt (d j) (d (j+1) t) t)
    {C : ℝ} (hC : 0 ≤ C) (hb : ∀ t : ℝ, 0 ≤ t → |d n t| ≤ C)
    {z : ℝ} (hz : 0 ≤ z) :
    |d 0 z - poly d n z| ≤ C*z^n := by
  induction n generalizing d z with
  | zero => simpa [poly] using hb z hz
  | succ n ih =>
    let e := fun j => d (j+1)
    let f := fun t => d 0 t - poly d (n+1) t
    let g := fun t => d 1 t - poly e n t
    have h : ∀ t ∈ Icc 0 z, HasDerivWithinAt f (g t) (Icc 0 z) t :=
      fun t ht => ((hd 0 t ht.1).sub (poly_deriv d n t)).hasDerivWithinAt
    have h' : ∀ t ∈ Ico 0 z, ‖g t‖ ≤ C*z^n := by
      intro t ht
      rw [Real.norm_eq_abs]
      exact (ih (d := e) (fun j => hd (j+1)) hb ht.1).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht.1 ht.2.le n) hC)
    have h₀ : f 0 = 0 := by
      unfold f poly
      rw [Finset.sum_range_succ']
      simp
    have H := norm_image_sub_le_of_norm_deriv_le_segment' h h' z (right_mem_Icc.mpr hz)
    rw [h₀,sub_zero,sub_zero,Real.norm_eq_abs,mul_assoc,← pow_succ] at H
    exact H

/-- The nth derivative in z of two factors (1+zu)^(-a)(1+zv)^(-b). -/
def jet : ℕ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ
  | 0, a, b, u, v, z => (1+z*u)^(-a) * (1+z*v)^(-b)
  | n+1, a, b, u, v, z =>
      -(u*a) * jet n (a+1) b u v z + -(v*b) * jet n a (b+1) u v z

def cost : ℕ → ℝ → ℝ → ℝ → ℝ
  | 0, _, _, _ => 1
  | n+1, a, b, A =>
      A*a * cost n (a+1) b A + A*b * cost n a (b+1) A

theorem cost_nonneg (n : ℕ) {a b A : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hA : 0 ≤ A) :
    0 ≤ cost n a b A := by
  induction n generalizing a b with
  | zero => exact zero_le_one
  | succ n ih =>
    rw [cost]
    exact add_nonneg (mul_nonneg (by positivity) (ih (by positivity) hb))
      (mul_nonneg (by positivity) (ih ha (by positivity)))

private theorem factor_deriv (a : ℝ) {u z : ℝ} (hu : 0 ≤ u) (hz : 0 ≤ z) :
    HasDerivAt (fun t : ℝ => (1+t*u)^(-a)) (-(u*a)*(1+z*u)^(-(a+1))) z := by
  have H : HasDerivAt (fun t : ℝ => 1+t*u) u z := by
    simpa using ((hasDerivAt_id' z).mul_const u).const_add 1
  convert H.rpow_const (p := -a) (.inl (by dsimp; positivity)) using 1
  rw [show -(a+1) = -a-1 by ring, mul_neg]

theorem jet_deriv (n : ℕ) (a b : ℝ) {u v z : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hz : 0 ≤ z) : HasDerivAt (jet n a b u v) (jet (n+1) a b u v z) z := by
  induction n generalizing a b with
  | zero =>
    convert (factor_deriv a hu hz).mul (factor_deriv b hv hz) using 1
    · funext t; rfl
    · simp only [jet]; ring
  | succ n ih =>
    convert ((ih (a+1) b).const_mul (-(u*a))).add
      ((ih a (b+1)).const_mul (-(v*b))) using 1 <;> rfl

theorem jet_bound (n : ℕ) {a b u v z A : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hu : u ∈ Icc 0 A) (hv : v ∈ Icc 0 A) (hz : 0 ≤ z) :
    |jet n a b u v z| ≤ cost n a b A := by
  have hA := hu.1.trans hu.2
  have hu' := hu.1
  have hv' := hv.1
  induction n generalizing a b with
  | zero =>
    rw [jet,cost,abs_of_nonneg (by positivity)]
    exact (mul_le_of_le_one_left (by positivity) (Real.rpow_le_one_of_one_le_of_nonpos (by simp [mul_nonneg hz hu'])
      (neg_nonpos.mpr ha))).trans
      (Real.rpow_le_one_of_one_le_of_nonpos (by simp [mul_nonneg hz hv']) (neg_nonpos.mpr hb))
  | succ n ih =>
    rw [jet,cost]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul,abs_neg,abs_of_nonneg (mul_nonneg hu' ha)]
      exact mul_le_mul (mul_le_mul_of_nonneg_right hu.2 ha) (ih (by positivity) hb)
        (abs_nonneg _) (by positivity)
    · rw [abs_mul,abs_neg,abs_of_nonneg (mul_nonneg hv' hb)]
      exact mul_le_mul (mul_le_mul_of_nonneg_right hv.2 hb) (ih ha (by positivity))
        (abs_nonneg _) (by positivity)

def G (u v z : ℝ) := (1+z*u)^(-(3/2 : ℝ)) * (1+z*v)^(-(3/2 : ℝ))
def coeff (n : ℕ) (u v : ℝ) := jet n (3/2) (3/2) u v 0 / n.factorial

theorem expansion (n : ℕ) {u v A z : ℝ} (hu : u ∈ Icc 0 A) (hv : v ∈ Icc 0 A)
    (hz : 0 ≤ z) :
    |G u v z - ∑ j ∈ Finset.range (n+1), z^j * coeff j u v| ≤
      cost (n+1) (3/2) (3/2) A * z^(n+1) :=
  positive_taylor (n+1) (d := fun j => jet j (3/2) (3/2) u v)
    (fun j _ ht => jet_deriv j _ _ hu.1 hv.1 ht)
    (cost_nonneg _ (by norm_num) (by norm_num) (hu.1.trans hu.2))
    (fun _ ht => jet_bound _ (by norm_num) (by norm_num) hu hv ht) hz

#print axioms poly_deriv
#print axioms positive_taylor
#print axioms jet_deriv
#print axioms jet_bound
#print axioms expansion
end HBL.V7.Item23

