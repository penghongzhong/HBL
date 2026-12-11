import Mathlib.Tactic

/-! Algebraic and finite summation certificate for R17. The actual
three-dimensional shell integral estimate is a separate analytic proof. -/

open scoped BigOperators
namespace HBL.V7.R17
noncomputable section

/-- The radial eigenvalue of the derivative of the cutoff vector field. -/
def radialEigen (v : ℝ) : ℝ := (1-3*v)/(1+v)^3

theorem radial_eigen_bounds (v : ℝ) (hv : 0 ≤ v) :
    -1/4 ≤ radialEigen v ∧ radialEigen v ≤ 1 := by
  have hp : 0 < (1+v)^3 := by positivity
  constructor
  · unfold radialEigen
    apply (le_div_iff₀ hp).2
    nlinarith only [show 0 ≤ (v-1)^2*(v+5) by positivity]
  · unfold radialEigen
    apply (div_le_iff₀ hp).2
    nlinarith only [hv, sq_nonneg v, show 0 ≤ v^3 by positivity]

/-- The tangential eigenvalues are in [0,1]. Together with the radial
bound this gives a uniform lower bound on the two-point defect. -/
theorem defect_bounds (d₁ d₂ e : ℝ)
    (h₁ : -3/4 ≤ d₁) (h₂ : -3/4 ≤ d₂)
    (h₃ : d₁ ≤ 3) (h₄ : d₂ ≤ 3)
    (he₁ : -1/4 ≤ e) (he₂ : e ≤ 1) :
    -10 ≤ d₁+d₂+2*e-8 ∧ d₁+d₂+2*e-8 ≤ 0 := by
  constructor <;> linarith

/-- The former lower bound -8 is false for the radial diagonal limit at
|x|²/M²=2. -/
theorem old_defect_counterexample :
    2*((3-(2:ℝ))/(1+2)^3)+2*radialEigen 2-8 = -224/27 := by
  norm_num [radialEigen]

private theorem min_pow_le (x : ℝ) (hx : 0 ≤ x) (k : ℕ) (hk : k ≤ 16) :
    min 1 (x^16) ≤ x^k := by
  by_cases h : x ≤ 1
  · have hpow : x^(16-k) ≤ 1 := pow_le_one₀ hx h
    have he : x^16 = x^k*x^(16-k) := by
      rw [← pow_add, show k+(16-k)=16 by omega]
    exact (min_le_right _ _).trans (he.symm ▸ mul_le_of_le_one_right (pow_nonneg hx _) hpow)
  · exact (min_le_left _ _).trans (one_le_pow₀ (le_of_not_ge h))

/-- Positive dyadic shells, one zero-mode factor. Here a=r^i, b=r^k,
r=2^(-1/16), and u=U^(-1/16). -/
theorem row_one (a b u : ℝ) (ha : 0 < a) (hb : 0 < b) (hu : 0 ≤ u) :
    b^16*a^8*min 1 ((u/(a*b))^16) ≤ u^7*a*b^9 := by
  have h := min_pow_le (u/(a*b)) (div_nonneg hu (mul_nonneg ha.le hb.le)) 7 (by decide)
  calc
    _ ≤ b^16*a^8*(u/(a*b))^7 := mul_le_mul_of_nonneg_left h (by positivity)
    _ = _ := by field_simp [ha.ne', hb.ne']

/-- Positive dyadic shells, two zero-mode factors. -/
theorem row_two (a b u : ℝ) (ha : 0 < a) (hb : 0 < b) (hu : 0 ≤ u) :
    b^16*a^16*min 1 ((u/(a*b))^16) ≤ u^14*a^2*b^2 := by
  have h := min_pow_le (u/(a*b)) (div_nonneg hu (mul_nonneg ha.le hb.le)) 14 (by decide)
  calc
    _ ≤ b^16*a^16*(u/(a*b))^14 := mul_le_mul_of_nonneg_left h (by positivity)
    _ = _ := by field_simp [ha.ne', hb.ne']

private theorem geom_mul (r : ℝ) (n : ℕ) :
    (∑ i ∈ Finset.range n, r^i)*(1-r) = 1-r^n := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [Finset.sum_range_succ, add_mul, ih, pow_succ]
      ring

theorem geom_bound (r : ℝ) (h0 : 0 ≤ r) (h1 : r < 1) (n : ℕ) :
    (∑ i ∈ Finset.range n, r^i) ≤ 1/(1-r) := by
  apply (le_div_iff₀ (sub_pos.mpr h1)).2
  rw [geom_mul]
  exact sub_le_self _ (pow_nonneg h0 _)

/-- A rectangular finite dyadic sum has a cutoff-independent bound.
The infinite nonnegative sum is obtained by monotone limits. -/
theorem rectangle (A : ℕ → ℕ → ℝ) (d r t : ℝ) (n m : ℕ)
    (hd : 0 ≤ d) (hr0 : 0 ≤ r) (hr1 : r < 1)
    (ht0 : 0 ≤ t) (ht1 : t < 1)
    (hA : ∀ i k, A i k ≤ d*r^i*t^k) :
    (∑ i ∈ Finset.range n, ∑ k ∈ Finset.range m, A i k) ≤
      d*(1/(1-r))*(1/(1-t)) := by
  have hsm : 0 ≤ ∑ k ∈ Finset.range m, t^k :=
    Finset.sum_nonneg (fun _ _ => pow_nonneg ht0 _)
  calc
    _ ≤ ∑ i ∈ Finset.range n, ∑ k ∈ Finset.range m, d*r^i*t^k :=
      Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun k _ => hA i k))
    _ = d*(∑ i ∈ Finset.range n, r^i)*(∑ k ∈ Finset.range m, t^k) := by
      simp_rw [← Finset.mul_sum]
      rw [← Finset.sum_mul, ← Finset.mul_sum]
    _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_left (geom_bound r hr0 hr1 n) hd)
        (geom_bound t ht0 ht1 m) hsm (by positivity)

/-- Finite sums of the actual polynomialized positive-shell row,
with one zero mode. The estimate is uniform in both cutoffs. -/
theorem positive_sum_one (r u : ℝ) (hr0 : 0 < r) (hr1 : r < 1)
    (hu : 0 ≤ u) (n m : ℕ) :
    (∑ i ∈ Finset.range n, ∑ k ∈ Finset.range m,
      (r^k)^16*(r^i)^8*min 1 ((u/(r^i*r^k))^16)) ≤
      u^7*(1/(1-r))*(1/(1-r^9)) := by
  have hr9 : r^9 < 1 := by
    calc
      r^9 = r*r^8 := by ring
      _ ≤ r := mul_le_of_le_one_right hr0.le (pow_le_one₀ hr0.le hr1.le)
      _ < 1 := hr1
  apply rectangle _ _ _ _ n m (pow_nonneg hu _) hr0.le hr1 (pow_nonneg hr0.le _) hr9
  intro i k
  refine (row_one (r^i) (r^k) u (pow_pos hr0 _) (pow_pos hr0 _) hu).trans_eq ?_
  rw [← pow_mul, Nat.mul_comm k 9, pow_mul]

/-- The two-zero-mode block has a stronger U^{-7/8} factor. -/
theorem positive_sum_two (r u : ℝ) (hr0 : 0 < r) (hr1 : r < 1)
    (hu : 0 ≤ u) (n m : ℕ) :
    (∑ i ∈ Finset.range n, ∑ k ∈ Finset.range m,
      (r^k)^16*(r^i)^16*min 1 ((u/(r^i*r^k))^16)) ≤
      u^14*(1/(1-r^2))*(1/(1-r^2)) := by
  have hr2 : r^2 < 1 := by
    calc
      r^2 = r*r := by ring
      _ ≤ r := mul_le_of_le_one_right hr0.le hr1.le
      _ < 1 := hr1
  apply rectangle _ _ _ _ n m (pow_nonneg hu _) (pow_nonneg hr0.le _) hr2 (pow_nonneg hr0.le _) hr2
  intro i k
  refine (row_two (r^i) (r^k) u (pow_pos hr0 _) (pow_pos hr0 _) hu).trans_eq ?_
  rw [← pow_mul, Nat.mul_comm i 2, pow_mul, ← pow_mul, Nat.mul_comm k 2, pow_mul]

#print axioms positive_sum_one
#print axioms positive_sum_two

/-- The two exponents leave an actual margin over the s^(-1/4)
neutral-mode loss. -/
theorem exponent_margins :
    (2/3:ℝ)*(7/16)-1/4=1/24 ∧ (2/3:ℝ)*(7/8)-1/2=1/12 := by
  norm_num

#print axioms radial_eigen_bounds
#print axioms defect_bounds
#print axioms old_defect_counterexample
#print axioms row_one
#print axioms row_two
#print axioms geom_bound
#print axioms rectangle
#print axioms exponent_margins
end
end HBL.V7.R17