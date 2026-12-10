module
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Normed.Ring.InfiniteSum
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.NormNum

public section

noncomputable section
open Set Filter Metric Complex
open scoped Topology
namespace HBL.V7.Original22

/-- The affine factor in the singular recurrence is A + i n. -/
def shift (γ : ℝ) (q : ℂ) : ℂ := γ + I * (-q - 1/4)

def coeff (A : ℂ) : ℕ → ℂ
  | 0 => 1
  | n + 1 => -(A + I*n) / ((2*(n:ℂ)+1)*(2*(n:ℂ)+2)) * coeff A n

theorem coeff_rec (A : ℂ) (n : ℕ) :
    (4*(n:ℂ)+2) * (n+1) * coeff A (n+1) = -(A+I*n) * coeff A n := by
  have h₁ : 2*(n:ℂ)+1 ≠ 0 := by exact_mod_cast (show (2*n+1:ℕ) ≠ 0 by omega)
  have h₂ : 2*(n:ℂ)+2 ≠ 0 := by exact_mod_cast (show (2*n+2:ℕ) ≠ 0 by omega)
  rw [coeff, show (4*(n:ℂ)+2) * (n+1) = (2*(n:ℂ)+1)*(2*(n:ℂ)+2) by ring,
    ← mul_assoc, mul_div_cancel₀ _ (mul_ne_zero h₁ h₂)]

theorem coeff_product (A : ℂ) (n : ℕ) :
    coeff A n = (-1 : ℂ)^n / (Nat.factorial (2*n) : ℂ) *
      ∏ j ∈ Finset.range n, (A + I*j) := by
  induction n with
  | zero => simp [coeff]
  | succ n ih =>
    rw [coeff, ih, Finset.prod_range_succ, show 2*(n+1)=2*n+1+1 by omega,
      Nat.factorial_succ, Nat.factorial_succ, pow_succ]
    push_cast
    rw [show 2*(n:ℂ)+1+1 = 2*(n:ℂ)+2 by ring]
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring

/-- An exponential majorant also covers terminating parameter values.
No division by an earlier coefficient is required. -/
def Majorant (c : ℕ → ℂ) (K M : ℝ) : Prop :=
  0 ≤ K ∧ 0 ≤ M ∧ ∀ n : ℕ, ‖c n‖ ≤ M * K^n / (n.factorial : ℝ)

theorem coeff_majorant (A : ℂ) : Majorant (coeff A) (1 + ‖A‖) 1 := by
  let K := 1 + ‖A‖
  have hk : 0 ≤ K := by unfold K; positivity
  refine ⟨hk, zero_le_one, ?_⟩
  intro n
  change ‖coeff A n‖ ≤ 1 * K^n / (n.factorial : ℝ)
  induction n with
  | zero => simp [coeff]
  | succ n ih =>
    have h := congrArg norm (coeff_rec A n)
    have hn : ‖4*(n:ℂ)+2‖ = 4*(n:ℝ)+2 := by
      rw [show 4*(n:ℂ)+2 = ((4*(n:ℝ)+2:ℝ):ℂ) by push_cast; rfl,
        Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have hn' : ‖(n:ℂ)+1‖ = (n:ℝ)+1 := by
      rw [show (n:ℂ)+1 = (((n:ℝ)+1:ℝ):ℂ) by push_cast; rfl,
        Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    rw [norm_mul, norm_mul, hn, hn', norm_mul, norm_neg] at h
    have hA : ‖A + I*n‖ ≤ (4*(n:ℝ)+2)*K := by
      apply (norm_add_le _ _).trans
      rw [norm_mul, norm_I, Complex.norm_natCast]
      unfold K
      nlinarith [norm_nonneg A, Nat.cast_nonneg (α := ℝ) n,
        mul_nonneg (norm_nonneg A) (Nat.cast_nonneg (α := ℝ) n)]
    apply le_of_mul_le_mul_left _ (show 0 < (4*(n:ℝ)+2)*(n+1) by positivity)
    rw [h]
    apply (mul_le_mul hA ih (norm_nonneg _) (by positivity)).trans
    rw [Nat.factorial_succ, pow_succ]
    push_cast
    have hn0 : (n:ℝ)+1 ≠ 0 := by positivity
    field_simp
    exact le_of_eq (by ring)

def D (c : ℕ → ℂ) (n : ℕ) : ℂ := (n+1:ℂ) * c (n+1)
def series (c : ℕ → ℂ) (z : ℂ) : ℂ := ∑' n : ℕ, c n * z^n

theorem Majorant.diff {c : ℕ → ℂ} {K M : ℝ} (h : Majorant c K M) :
    Majorant (D c) K (M*K) := by
  refine ⟨h.1, mul_nonneg h.2.1 h.1, ?_⟩
  intro n
  have hn : ‖(n:ℂ)+1‖ = (n:ℝ)+1 := by
    rw [show (n:ℂ)+1 = (((n:ℝ)+1:ℝ):ℂ) by push_cast; rfl,
      Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  rw [D, norm_mul, hn]
  apply (mul_le_mul_of_nonneg_left (h.2.2 (n+1)) (by positivity)).trans
  rw [Nat.factorial_succ, pow_succ]
  push_cast
  have hn0 : (n:ℝ)+1 ≠ 0 := by positivity
  field_simp
  exact le_of_eq (by ring)

theorem Majorant.power {c : ℕ → ℂ} {K M : ℝ} (h : Majorant c K M)
    (R : ℝ) (hr : 0 ≤ R) : Summable (fun n => ‖c n‖ * R^n) := by
  apply Summable.of_nonneg_of_le (fun n => by positivity) _
    ((Real.summable_pow_div_factorial (K*R)).mul_left M)
  intro n
  apply (mul_le_mul_of_nonneg_right (h.2.2 n) (pow_nonneg hr _)).trans
  rw [mul_pow]
  exact le_of_eq (by ring)

theorem Majorant.summable {c : ℕ → ℂ} {K M : ℝ} (h : Majorant c K M)
    (z : ℂ) : Summable (fun n => c n * z^n) := by
  apply Summable.of_norm
  simpa only [norm_mul, norm_pow] using h.power ‖z‖ (norm_nonneg z)

theorem Majorant.derivative {c : ℕ → ℂ} {K M : ℝ} (h : Majorant c K M)
    (z : ℂ) : HasDerivAt (series c) (series (D c) z) z := by
  let R := ‖z‖ + 1
  have hr : 0 < R := by unfold R; positivity
  have hz : z ∈ ball (0:ℂ) R := mem_ball_zero_iff.mpr (by unfold R; linarith)
  have hterm (n : ℕ) (y : ℂ) :
      HasDerivAt (fun w => c (n+1) * w^(n+1)) (D c n * y^n) y := by
    convert ((hasDerivAt_id' y).pow (n+1)).const_mul (c (n+1)) using 1
    simp only [Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel, D]
    ring
  have hd : HasDerivAt (fun w : ℂ => ∑' n : ℕ, c (n+1) * w^(n+1))
      (series (D c) z) z := by
    apply hasDerivAt_tsum_of_isPreconnected (g := fun n w => c (n+1) * w^(n+1))
      (g' := fun n w => D c n * w^n) (u := fun n => ‖D c n‖ * R^n)
      (y₀ := 0) (h.diff.power R hr.le) isOpen_ball
      (convex_ball (0:ℂ) R).isPreconnected (fun n y _ => hterm n y) _ (mem_ball_self hr) _ hz
    · intro n y hy
      rw [norm_mul, norm_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _)
        (mem_ball_zero_iff.mp hy).le _) (norm_nonneg _)
    · exact (summable_nat_add_iff 1).2 (h.summable 0)
  apply (hd.const_add (c 0)).congr_of_eventuallyEq
  filter_upwards with w
  unfold series
  rw [(h.summable w).tsum_eq_zero_add]
  simp

theorem Majorant.euler {c : ℕ → ℂ} {K M : ℝ} (h : Majorant c K M) (z : ℂ) :
    HasSum (fun n : ℕ => (n:ℂ) * c n * z^n) (z * series (D c) z) := by
  rw [← hasSum_nat_add_iff' 1]
  simp only [Finset.sum_range_one, Nat.cast_zero, zero_mul, sub_zero]
  convert (h.diff.summable z).hasSum.mul_left z using 1
  · funext n
    simp only [D, pow_succ, Nat.cast_add, Nat.cast_one]
    ring
  · rfl

/-- Differential equation of the entire function G with Φ(y) = G(y²)/y. -/
theorem entire_ode (A z : ℂ) :
    4 * (z * series (D (D (coeff A))) z) + 2 * series (D (coeff A)) z +
    (I * (z * series (D (coeff A)) z) + A * series (coeff A) z) = 0 := by
  have h := coeff_majorant A
  have hs := (((h.diff.euler z).mul_left 4).add
    ((h.diff.summable z).hasSum.mul_left 2)).add
      (((h.euler z).mul_left I).add ((h.summable z).hasSum.mul_left A))
  apply hs.unique
  convert (hasSum_zero : HasSum (fun _ : ℕ => (0:ℂ)) 0) using 1
  funext n
  dsimp [D]
  linear_combination z^n * coeff_rec A n

def complexBranch (A z : ℂ) := series (coeff A) (z^2) / z
def branchDeriv (A z : ℂ) := 2 * series (D (coeff A)) (z^2) - series (coeff A) (z^2) / z^2
def branchDeriv2 (A z : ℂ) := 4 * z * series (D (D (coeff A))) (z^2) -
  2 * series (D (coeff A)) (z^2) / z + 2 * series (coeff A) (z^2) / z^3

theorem complex_first (A z : ℂ) (hz : z ≠ 0) :
    HasDerivAt (complexBranch A) (branchDeriv A z) z := by
  have h := ((coeff_majorant A).derivative (z^2)).comp z ((hasDerivAt_id' z).pow 2)
  convert h.div (hasDerivAt_id' z) hz using 1
  · rfl
  unfold branchDeriv
  norm_num [Function.comp_def]
  field_simp

theorem complex_second (A z : ℂ) (hz : z ≠ 0) :
    HasDerivAt (branchDeriv A) (branchDeriv2 A z) z := by
  have hp := (hasDerivAt_id' z).pow 2
  have hg := ((coeff_majorant A).derivative (z^2)).comp z hp
  have hg' := ((coeff_majorant A).diff.derivative (z^2)).comp z hp
  convert (hg'.const_mul 2).sub (hg.div hp (pow_ne_zero 2 hz)) using 1
  · rfl
  unfold branchDeriv2
  norm_num [Function.comp_def]
  field_simp
  ring

def phi (A : ℂ) (y : ℝ) := complexBranch A y

/-- The radial self-similar operator, with real differentiation and complex values. -/
def radialOp (γ : ℝ) (q : ℂ) (F : ℝ → ℂ) (y : ℝ) : ℂ :=
  deriv (deriv F) y + 2/(y:ℂ) * deriv F y + I/2 * (y:ℂ) * deriv F y +
    (γ + I * (1/4-q)) * F y

theorem real_ode (γ : ℝ) (q : ℂ) (y : ℝ) (hy : 0 < y) :
    DifferentiableAt ℝ (phi (shift γ q)) y ∧
    DifferentiableAt ℝ (deriv (phi (shift γ q))) y ∧
    radialOp γ q (phi (shift γ q)) y = 0 := by
  let A := shift γ q
  have hy' : (y:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hy.ne'
  have h₁ : HasDerivAt (phi A) (branchDeriv A y) y := (complex_first A y hy').comp_ofReal
  have h₂ : HasDerivAt (deriv (phi A)) (branchDeriv2 A y) y := by
    apply (complex_second A y hy').comp_ofReal.congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds hy] with x hx
    exact (complex_first A x (Complex.ofReal_ne_zero.mpr hx.ne')).comp_ofReal.deriv
  refine ⟨h₁.differentiableAt, h₂.differentiableAt, ?_⟩
  change radialOp γ q (phi A) y = 0
  rw [radialOp, h₂.deriv, h₁.deriv]
  unfold branchDeriv branchDeriv2 phi complexBranch
  calc
    _ = (4 * ((y:ℂ)^2 * series (D (D (coeff A))) ((y:ℂ)^2)) +
          2 * series (D (coeff A)) ((y:ℂ)^2) +
          (I * ((y:ℂ)^2 * series (D (coeff A)) ((y:ℂ)^2)) +
            A * series (coeff A) ((y:ℂ)^2))) / y := by
      unfold A shift
      field_simp
      ring
    _ = 0 := by rw [entire_ode, zero_div]

theorem series_zero {c : ℕ → ℂ} {K M : ℝ} (h : Majorant c K M) :
    series c 0 = c 0 := by
  unfold series
  rw [(h.summable 0).tsum_eq_zero_add]
  simp

/-- The pole has residue one and the next coefficient is recovered by a genuine limit. -/
theorem normalized_limits (A : ℂ) :
    Tendsto (fun y : ℝ => (y:ℂ) * phi A y) (𝓝[>] 0) (𝓝 1) ∧
    Tendsto (fun y : ℝ => (phi A y - (y:ℂ)⁻¹) / y) (𝓝[>] 0) (𝓝 (coeff A 1)) := by
  have h := coeff_majorant A
  have hg0 : series (coeff A) 0 = 1 := series_zero h
  have hd0 : series (D (coeff A)) 0 = coeff A 1 := by rw [series_zero h.diff]; simp [D]
  have hs : Tendsto (fun y : ℝ => (y:ℂ)^2) (𝓝[>] 0) (𝓝 (0:ℂ)) := by
    have ht : Tendsto (fun y : ℝ => (y:ℂ)) (𝓝[>] 0) (𝓝 ((0:ℝ):ℂ)) :=
      Complex.continuous_ofReal.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    simpa using ht.pow 2
  have hs' : Tendsto (fun y : ℝ => (y:ℂ)^2) (𝓝[>] 0) (𝓝[≠] (0:ℂ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨hs, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with y hy
    exact pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr (ne_of_gt (show 0 < y from hy)))
  constructor
  · have ht := (h.derivative 0).continuousAt.tendsto.comp hs
    rw [hg0] at ht
    apply ht.congr'
    filter_upwards [self_mem_nhdsWithin] with y hy
    have hne : (y:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt (show 0 < y from hy))
    exact (mul_div_cancel₀ _ hne).symm
  · have ht := (hasDerivAt_iff_tendsto_slope_zero.mp (h.derivative 0)).comp hs'
    rw [hg0, hd0] at ht
    apply ht.congr'
    filter_upwards [self_mem_nhdsWithin] with y hy
    have hne : (y:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt (show 0 < y from hy))
    simp only [Function.comp_apply, zero_add, smul_eq_mul, phi, complexBranch]
    field_simp

def omega (γ ν : ℝ) := γ / (2 * ν)
def beta (ν : ℝ) := (1 + 2 * ν) / (4 * ν)
def innerSlope (γ ν : ℝ) : ℂ := -(omega γ ν : ℂ)/2 + I * beta ν / 4

theorem first_match (γ ν : ℝ) (hν : 0 < ν) :
    coeff (shift γ (ν/2)) 1 = -(γ:ℂ)/2 + I*(1+2*ν)/8 ∧
    coeff (shift γ (ν/2)) 1 = 2*(ν:ℂ) * innerSlope γ ν := by
  have h1 : coeff (shift γ (ν/2)) 1 = -(γ:ℂ)/2 + I*(1+2*ν)/8 := by
    norm_num [coeff, shift]
    ring
  refine ⟨h1, ?_⟩
  rw [h1]
  unfold innerSlope omega beta
  push_cast
  have hne : (ν:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hν.ne'
  field_simp
  ring

/-- Pull back precisely the R⁻¹ and R terms of the first inner expansion. -/
theorem inner_pullback (γ ν τ y : ℝ) (hν : 0 < ν) (hτ : 0 < τ) (hy : 0 < y) :
    let R : ℂ := (τ ^ (-ν) : ℝ) * (y:ℂ)
    ((τ ^ (-(ν/2)) : ℝ):ℂ) * (R⁻¹ + 2*ν*((τ ^ (2*ν) : ℝ):ℂ) * innerSlope γ ν * R) =
      ((τ ^ (ν/2) : ℝ):ℂ) *
        (coeff (shift γ (ν/2)) 0 * (y:ℂ)⁻¹ + coeff (shift γ (ν/2)) 1 * (y:ℂ)) := by
  have h2 : τ ^ ν = (τ ^ (ν/2))^2 := by
    rw [← Real.rpow_mul_natCast hτ.le]
    norm_num
  have h4 : τ ^ (2 * ν) = (τ ^ (ν/2))^4 := by
    rw [← Real.rpow_mul_natCast hτ.le]
    push_cast
    congr 1
    ring
  dsimp only
  rw [Real.rpow_neg hτ.le, Real.rpow_neg hτ.le, h2, h4, (first_match γ ν hν).2, coeff]
  push_cast
  have ht : ((τ ^ (ν/2) : ℝ):ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos hτ _).ne'
  have hne : (y:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hy.ne'
  field_simp

open Finset

/-- Rising factorial, including the empty product. -/
def poch (a : ℂ) (n : ℕ) : ℂ := ∏ k ∈ range n, (a + k)

/-- The usual defining series of ₁F₁, with Pochhammer numerator and denominator. -/
def kummer (a b w : ℂ) : ℂ := ∑' n : ℕ, poch a n / (poch b n * n.factorial) * w^n

private def e (n : ℕ) : ℂ := (I/4)^n / n.factorial

private theorem e_rec (n : ℕ) : ((n:ℂ)+1) * e (n+1) = I/4 * e n := by
  have h : (n:ℂ)+1 ≠ 0 := by exact_mod_cast (show (n+1:ℕ) ≠ 0 by omega)
  unfold e
  rw [Nat.factorial_succ, pow_succ]
  push_cast
  field_simp

private def productCoeff (A : ℂ) (n : ℕ) : ℂ :=
  ∑ k ∈ range (n+1), coeff A k * e (n-k)

private def weighted (A : ℂ) (n : ℕ) : ℂ :=
  ∑ k ∈ range (n+1), (k:ℂ) * coeff A k * e (n-k)

/-- Distribute the total degree over the two factors of the Cauchy product. -/
private theorem conv_step (A : ℂ) (n : ℕ) :
    ((n:ℂ)+1) * productCoeff A (n+1) = weighted A (n+1) + I/4 * productCoeff A n := by
  rw [← sub_eq_iff_eq_add']
  unfold productCoeff weighted
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.sum_range_succ]
  simp only [Nat.cast_add, Nat.cast_one, mul_assoc, sub_self, add_zero]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro k hk
  have hkn : k ≤ n := Nat.le_of_lt_succ (mem_range.mp hk)
  rw [show n+1-k = n-k+1 by omega]
  have he := e_rec (n-k)
  rw [Nat.cast_sub hkn] at he
  linear_combination coeff A k * he

/-- The residual degree in the exponential factor shifts to the preceding
diagonal without a boundary contribution, including the case n = 0. -/
private theorem shift_weight (A : ℂ) (n : ℕ) :
    (∑ k ∈ range (n+1), ((n-k:ℕ):ℂ) * ((k:ℂ)+1) * coeff A (k+1) * e (n-k)) =
      I/4 * weighted A n := by
  unfold weighted
  rw [Finset.sum_range_succ, Finset.sum_range_succ' (fun k : ℕ => (k:ℂ) * coeff A k * e (n-k))]
  simp only [Nat.sub_self, Nat.cast_zero, zero_mul, add_zero, Nat.cast_add, Nat.cast_one]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro k hk
  have hkn := mem_range.mp hk
  rw [show n-k = n-(k+1)+1 by omega, Nat.cast_add, Nat.cast_one]
  linear_combination ((k:ℂ)+1) * coeff A (k+1) * e_rec (n-(k+1))

private theorem weighted_step (A : ℂ) (n : ℕ) :
    (4*(n:ℂ)+2) * weighted A (n+1) = -A * productCoeff A n := by
  unfold weighted
  rw [Finset.sum_range_succ']
  simp only [Nat.cast_add, Nat.cast_one, Nat.succ_sub_succ_eq_sub,
    Nat.cast_zero, zero_mul, add_zero]
  calc
    _ = (∑ k ∈ range (n+1), -(A + I*k) * coeff A k * e (n-k)) +
        4 * ∑ k ∈ range (n+1), ((n-k:ℕ):ℂ) * ((k:ℂ)+1) * coeff A (k+1) * e (n-k) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl ?_
      intro k hk
      rw [Nat.cast_sub (Nat.le_of_lt_succ (mem_range.mp hk))]
      linear_combination e (n-k) * coeff_rec A k
    _ = _ := by
      rw [shift_weight]
      unfold productCoeff weighted
      rw [← mul_assoc, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl ?_
      intro k _
      ring

def kummerParam (γ : ℝ) (q : ℂ) := q + 3/4 + I * γ

private theorem conv_rec (γ : ℝ) (q : ℂ) (n : ℕ) :
    (4*(n:ℂ)+2) * (n+1) * productCoeff (shift γ q) (n+1) =
      I * (kummerParam γ q + n) * productCoeff (shift γ q) n := by
  have hh : I * (kummerParam γ q + n) = -shift γ q + (4*(n:ℂ)+2)*(I/4) := by
    unfold shift kummerParam
    linear_combination (γ:ℂ) * Complex.I_sq
  rw [mul_assoc, conv_step, mul_add, weighted_step, hh]
  ring

private theorem conv_formula (γ : ℝ) (q : ℂ) (n : ℕ) :
    productCoeff (shift γ q) n =
      poch (kummerParam γ q) n / (poch (1/2) n * n.factorial) * (I/4)^n := by
  induction n with
  | zero => simp [productCoeff, coeff, e, poch]
  | succ n ih =>
    have h1 : (n:ℂ)+1 ≠ 0 := by exact_mod_cast (show (n+1:ℕ) ≠ 0 by omega)
    have h2 : 4*(n:ℂ)+2 ≠ 0 := by exact_mod_cast (show (4*n+2:ℕ) ≠ 0 by omega)
    have hb : (1:ℂ)/2 + n ≠ 0 := by
      rw [show (1:ℂ)/2 + n = (((1:ℝ)/2 + n:ℝ):ℂ) by push_cast; rfl]
      exact Complex.ofReal_ne_zero.mpr (by positivity)
    apply mul_left_cancel₀ (mul_ne_zero h2 h1)
    rw [conv_rec, ih]
    unfold poch
    rw [Finset.prod_range_succ, Finset.prod_range_succ, Nat.factorial_succ, pow_succ]
    push_cast
    rw [show 4*(n:ℂ)+2 = 4*((1:ℂ)/2+n) by ring]
    have cancel (a b c d f g x : ℂ) (hd : d ≠ 0) (hg : g ≠ 0) :
        I*a * (b/(c*f)*x) = 4*d*g * (b*a/(c*d*(g*f)) * (x*(I/4))) := by
      calc
        _ = (I*a * (b/(c*f)*x)) * (d*d⁻¹) * (g*g⁻¹) := by
          rw [mul_inv_cancel₀ hd, mul_inv_cancel₀ hg, mul_one, mul_one]
        _ = _ := by
          simp only [div_eq_mul_inv, mul_inv_rev]
          ring
    exact cancel _ _ _ _ _ _ _ hb h1

theorem abs_sum (A z : ℂ) : Summable (fun n : ℕ => ‖coeff A n * z^n‖) := by
  simpa only [norm_mul, norm_pow] using (coeff_majorant A).power ‖z‖ (norm_nonneg z)

/-- Explicit Kummer identification from the absolutely convergent exponential
and Frobenius series. No special-function identity is assumed. -/
theorem kummer_identity (γ : ℝ) (q z : ℂ) :
    Summable (fun n : ℕ =>
      ‖poch (kummerParam γ q) n / (poch (1/2) n * n.factorial) * (I*z/4)^n‖) ∧
    series (coeff (shift γ q)) z =
      Complex.exp (-I*z/4) * kummer (kummerParam γ q) (1/2) (I*z/4) := by
  have he : Summable (fun n : ℕ => ‖(I*z/4)^n / (n.factorial : ℂ)‖) := by
    simpa only [norm_div, norm_pow, Complex.norm_natCast] using
      Real.summable_pow_div_factorial ‖I*z/4‖
  have hh (n : ℕ) :
      (∑ k ∈ range (n + 1), (coeff (shift γ q) k * z^k) *
        ((I*z/4)^(n-k) / ((n-k).factorial : ℂ))) =
      poch (kummerParam γ q) n / (poch (1/2) n * n.factorial) * (I*z/4)^n := by
    calc
      _ = productCoeff (shift γ q) n * z^n := by
        unfold productCoeff
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl ?_
        intro k hk
        have hkn : k ≤ n := Nat.le_of_lt_succ (mem_range.mp hk)
        have hp : z^n = z^k * z^(n-k) := by rw [← pow_add, Nat.add_sub_of_le hkn]
        unfold e
        rw [hp, show I*z/4 = I/4*z by ring, mul_pow]
        ring
      _ = _ := by
        rw [conv_formula, show I*z/4 = I/4*z by ring, mul_pow]
        ring
  have ha := abs_sum (shift γ q) z
  have ht := tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm ha he
  have hn := summable_norm_sum_mul_range_of_summable_norm ha he
  simp_rw [hh] at ht hn
  refine ⟨hn, ?_⟩
  have hx : Complex.exp (I*z/4) = ∑' n : ℕ, (I*z/4)^n / (n.factorial : ℂ) := by
    rw [Complex.exp_eq_exp_ℂ, NormedSpace.exp_eq_tsum_div]
  rw [← hx] at ht
  unfold kummer series
  rw [← ht, mul_left_comm, ← Complex.exp_add, show -I*z/4 + I*z/4 = 0 by ring,
    Complex.exp_zero, mul_one]

theorem laurent_series (A : ℂ) (y : ℝ) (hy : 0 < y) :
    HasSum (fun n : ℕ => coeff A n * (y:ℂ)^(2*(n:ℤ)-1)) (phi A y) := by
  have hne : (y:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hy.ne'
  convert ((coeff_majorant A).summable ((y:ℂ)^2)).hasSum.div_const (y:ℂ) using 1
  · funext n
    rw [zpow_sub₀ hne, zpow_one, show 2*(n:ℤ) = ((2*n:ℕ):ℤ) by push_cast; rfl,
      zpow_natCast, pow_mul, mul_div_assoc]
  · rfl

theorem poch_half_ne_zero (n : ℕ) : poch (1/2) n ≠ 0 := by
  unfold poch
  apply Finset.prod_ne_zero_iff.mpr
  intro j _
  rw [show (1:ℂ)/2 + j = (((1:ℝ)/2 + j:ℝ):ℂ) by push_cast; rfl]
  exact Complex.ofReal_ne_zero.mpr (by positivity)

/-- Item 22. The singular branch for every complex q, its two convergent
representations, the differential equation on the positive real axis, and
the exact first overlap with the inner expansion. -/
theorem original22_frobenius (γ : ℝ) (q : ℂ) :
    let c := coeff (shift γ q)
    let Φ := phi (shift γ q)
    c 0 = 1 ∧
    (∀ n : ℕ, c (n+1) = -(γ + I*((n:ℂ)-q-1/4)) /
      ((2*(n:ℂ)+1)*(2*(n:ℂ)+2)) * c n) ∧
    (∀ n : ℕ, c n = (-1 : ℂ)^n / (Nat.factorial (2*n) : ℂ) *
      ∏ j ∈ range n, (γ + I*((j:ℂ)-q-1/4))) ∧
    (∀ n : ℕ, poch (1/2) n ≠ 0) ∧
    (∀ z : ℂ, Summable (fun n : ℕ => ‖c n * z^n‖) ∧
      DifferentiableAt ℂ (series c) z ∧
      Summable (fun n : ℕ => ‖poch (q+3/4+I*γ) n / (poch (1/2) n * n.factorial) *
        (I*z/4)^n‖)) ∧
    (∀ y : ℝ, 0 < y →
      HasSum (fun n : ℕ => c n * (y:ℂ)^(2*(n:ℤ)-1)) (Φ y) ∧
      Φ y = (y:ℂ)⁻¹ * Complex.exp (-I*(y:ℂ)^2/4) *
        kummer (q+3/4+I*γ) (1/2) (I*(y:ℂ)^2/4) ∧
      DifferentiableAt ℝ Φ y ∧ DifferentiableAt ℝ (deriv Φ) y ∧ radialOp γ q Φ y = 0) ∧
    (Tendsto (fun y : ℝ => (y:ℂ) * Φ y) (𝓝[>] 0) (𝓝 1) ∧
      Tendsto (fun y : ℝ => (Φ y - (y:ℂ)⁻¹) / y) (𝓝[>] 0) (𝓝 (c 1))) ∧
    ∀ ν : ℝ, 0 < ν →
      let c₀ := coeff (shift γ (ν/2))
      c₀ 1 = -(γ:ℂ)/2 + I*(1+2*ν)/8 ∧
      c₀ 1 = 2*(ν:ℂ) * (-(omega γ ν : ℂ)/2 + I * beta ν / 4) ∧
      ∀ τ y : ℝ, 0 < τ → 0 < y →
        let R : ℂ := (τ ^ (-ν) : ℝ) * (y:ℂ)
        ((τ ^ (-(ν/2)) : ℝ):ℂ) *
          (R⁻¹ + 2*ν*((τ ^ (2*ν) : ℝ):ℂ) * innerSlope γ ν * R) =
          ((τ ^ (ν/2) : ℝ):ℂ) * (c₀ 0 * (y:ℂ)⁻¹ + c₀ 1 * (y:ℂ)) := by
  have hshift (n : ℕ) : shift γ q + I*n = γ + I*((n:ℂ)-q-1/4) := by
    unfold shift
    ring
  dsimp only
  refine ⟨rfl, ?_, ?_, poch_half_ne_zero, ?_, ?_, normalized_limits _, ?_⟩
  · intro n
    rw [coeff, hshift]
  · intro n
    rw [coeff_product]
    simp_rw [hshift]
  · intro z
    exact ⟨abs_sum _ _, ((coeff_majorant _).derivative z).differentiableAt,
      (kummer_identity γ q z).1⟩
  · intro y hy
    refine ⟨laurent_series _ y hy, ?_, real_ode γ q y hy⟩
    rw [phi, complexBranch, (kummer_identity γ q ((y:ℂ)^2)).2]
    unfold kummerParam
    ring
  · intro ν hν
    exact ⟨(first_match γ ν hν).1, (first_match γ ν hν).2,
      fun τ y => inner_pullback γ ν τ y hν⟩

#print axioms HBL.V7.Original22.original22_frobenius

end HBL.V7.Original22

