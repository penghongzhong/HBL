module
public import HBL.V7.Original22Frobenius
import all HBL.V7.Original22Frobenius
public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

public section
noncomputable section
open Set Filter Metric Complex HBL.V7.Original22
open scoped Topology
namespace HBL.V7.Original27

def Nonres (σ : ℂ) := ∀ n : ℕ, σ + 2 + n ≠ 0

def d (γ : ℝ) (q σ : ℂ) : ℕ → ℂ
 | 0 => 1 / ((σ + 2)*(σ + 3))
 | n+1 => -(γ + I*((n:ℂ)+σ/2+5/4-q)) / ((σ + 4 + 2*n)*(σ + 5 + 2*n)) * d γ q σ n

theorem spacing {σ : ℂ} (hs : Nonres σ) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∀ n : ℕ, δ * (n+1) ≤ ‖σ+2+n‖ := by
  obtain ⟨N,hN⟩ := exists_nat_gt (2 * ‖σ+2‖ + 1)
  let f (n : ℕ) : ℝ := ‖σ+2+n‖ / (n+1)
  obtain ⟨k,hk,hmin⟩ := (Finset.range (N+1)).exists_min_image f
    ⟨0, Finset.mem_range.mpr (by omega)⟩
  have hf : 0 < f k := div_pos (norm_pos_iff.mpr (hs k)) (by positivity)
  refine ⟨min (f k) (1/2), by positivity, (min_le_right _ _).trans (by norm_num), ?_⟩
  intro n
  by_cases hn : n ≤ N
  · apply (le_div_iff₀ (by positivity : (0:ℝ) < n+1)).mp
    exact (min_le_left _ _).trans (hmin n (Finset.mem_range.mpr (by omega)))
  · have hn' : (N:ℝ) ≤ n := by exact_mod_cast (by omega : N ≤ n)
    apply (mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity : (0:ℝ) ≤ n+1)).trans
    have h := norm_sub_le (σ+2+n) (σ+2)
    rw [add_sub_cancel_left, Complex.norm_natCast] at h
    linarith

theorem localSpacing {σ : ℂ} (hs : Nonres σ) :
    ∃ r : ℝ, 0 < r ∧ ∀ w ∈ ball σ r, ‖w‖ ≤ ‖σ‖+1 ∧
      ∀ n : ℕ, r * (n+1) ≤ ‖w+2+n‖ := by
  obtain ⟨δ,hδ,hδ',hb⟩ := spacing hs
  refine ⟨δ/2, by positivity, ?_⟩
  intro w hw
  rw [mem_ball, dist_eq_norm] at hw
  have h := norm_add_le (w-σ) σ
  rw [sub_add_cancel] at h
  refine ⟨by linarith, ?_⟩
  intro n
  have h' := norm_sub_le (w+2+n) (w-σ)
  rw [show w+2+n-(w-σ)=σ+2+n by ring] at h'
  nlinarith [hb n, mul_nonneg hδ.le (Nat.cast_nonneg (α := ℝ) n)]

theorem nonres_of_gap {w : ℂ} {r : ℝ} (hr : 0 < r)
    (h : ∀ n : ℕ, r * (n+1) ≤ ‖w+2+n‖) : Nonres w :=
  fun n => norm_pos_iff.mp (lt_of_lt_of_le (by positivity) (h n))

theorem open_nonres : IsOpen {w | Nonres w} := by
  apply Metric.isOpen_iff.mpr
  intro σ hs
  obtain ⟨r,hr,h⟩ := localSpacing hs
  exact ⟨r, hr, fun w hw => nonres_of_gap hr (h w hw).2⟩

theorem gaps {σ : ℂ} (hs : Nonres σ) (n : ℕ) :
    σ+4+2*n ≠ 0 ∧ σ+5+2*n ≠ 0 := by
  constructor
  · convert hs (2*n+2) using 1
    push_cast
    ring
  · convert hs (2*n+3) using 1
    push_cast
    ring

theorem d_diff (γ : ℝ) (q : ℂ) {σ : ℂ} (hs : Nonres σ) (n : ℕ) :
    DifferentiableAt ℂ (fun z => d γ q z n) σ := by
  induction n with
  | zero =>
    simp only [d]
    have a : σ+2 ≠ 0 := by simpa using hs 0
    have b : σ+3 ≠ 0 := by convert hs 1 using 1; norm_num; ring
    have hd := mul_ne_zero a b
    fun_prop (disch := assumption)
  | succ n ih =>
    simp only [d]
    apply DifferentiableAt.mul _ ih
    have hd := mul_ne_zero (gaps hs n).1 (gaps hs n).2
    fun_prop (disch := assumption)

theorem d_bound (γ : ℝ) (q : ℂ) {σ : ℂ} (hs : Nonres σ) :
    ∃ r K M : ℝ, 0 < r ∧ ∀ w ∈ ball σ r, Nonres w ∧ Majorant (d γ q w) K M := by
  obtain ⟨r,hr,h⟩ := localSpacing hs
  let C := ‖(γ:ℂ)‖ + ‖σ‖ + ‖(5/4 : ℂ)‖ + ‖q‖ + 2
  let K := C / (r*r)
  have hc : 0 < C := by unfold C; positivity
  have hk : 0 < K := by unfold K; positivity
  refine ⟨r, K, 1/(r*r), hr, ?_⟩
  intro w hw
  obtain ⟨hw₀, hw₁⟩ := h w hw
  refine ⟨nonres_of_gap hr hw₁, hk.le, by positivity, ?_⟩
  intro n
  induction n with
  | zero =>
    have h₁ := hw₁ 0
    have h₂ := hw₁ 1
    simp only [Nat.cast_zero, zero_add, add_zero, mul_one] at h₁
    rw [Nat.cast_one, Nat.cast_one, show w+2+1=w+3 by ring] at h₂
    simp only [d, norm_div, norm_one, norm_mul, Nat.factorial_zero, Nat.cast_one,
      pow_zero, mul_one, div_one]
    exact one_div_le_one_div_of_le (by positivity) (mul_le_mul h₁ (by linarith) hr.le (norm_nonneg _))
  | succ n ih =>
    have h₁ : r*(n+1) ≤ ‖w+4+2*n‖ := by
      have t := hw₁ (2*n+2)
      push_cast at t
      rw [show w+2+(2*n+2) = w+4+2*n by ring] at t
      exact le_trans (mul_le_mul_of_nonneg_left (by linarith [Nat.cast_nonneg (α := ℝ) n]) hr.le) t
    have h₂ : r*(n+1) ≤ ‖w+5+2*n‖ := by
      have t := hw₁ (2*n+3)
      push_cast at t
      rw [show w+2+(2*n+3) = w+5+2*n by ring] at t
      exact le_trans (mul_le_mul_of_nonneg_left (by linarith [Nat.cast_nonneg (α := ℝ) n]) hr.le) t
    have h₃ : ‖(γ:ℂ) + I*((n:ℂ)+w/2+5/4-q)‖ ≤ C*(n+1) := by
      apply (norm_add_le _ _).trans
      rw [norm_mul, norm_I, one_mul]
      have ha := norm_sub_le ((n:ℂ)+w/2+5/4) q
      have hb := norm_add_le ((n:ℂ)+w/2) (5/4:ℂ)
      have hd := norm_add_le (n:ℂ) (w/2)
      rw [Complex.norm_natCast, norm_div, Complex.norm_ofNat] at hd
      have hc' : 1 ≤ C := by unfold C; linarith [norm_nonneg (γ:ℂ), norm_nonneg σ, norm_nonneg (5/4:ℂ), norm_nonneg q]
      have he := mul_le_mul_of_nonneg_right hc' (Nat.cast_nonneg (α := ℝ) n)
      unfold C at he ⊢
      linarith [norm_nonneg (γ:ℂ), norm_nonneg σ]
    rw [d, norm_mul, norm_div, norm_neg, norm_mul]
    apply (mul_le_mul (div_le_div₀ (by positivity) h₃ (by positivity : 0 < (r*(n+1))*(r*(n+1)))
      (mul_le_mul h₁ h₂ (by positivity) (norm_nonneg _))) ih (norm_nonneg _) (by positivity)).trans
    rw [Nat.factorial_succ, pow_succ]
    push_cast
    unfold K
    have hp : 0 < (n:ℝ)+1 := by positivity
    exact le_of_eq (by field_simp)


def jet (γ : ℝ) (q : ℂ) (l : ℕ) (σ : ℂ) (n : ℕ) :=
  iteratedDeriv l (fun w => d γ q w n) σ

theorem jet_diff (γ : ℝ) (q : ℂ) (l : ℕ) {σ : ℂ} (hs : Nonres σ) (n : ℕ) :
    HasDerivAt (fun w => jet γ q l w n) (jet γ q (l+1) σ n) σ := by
  have h : DifferentiableOn ℂ (iteratedDeriv l (fun w => d γ q w n)) {w | Nonres w} := by
    induction l with
    | zero =>
      rw [iteratedDeriv_zero]
      exact fun _ hw => (d_diff γ q hw n).differentiableWithinAt
    | succ l ih =>
      rw [iteratedDeriv_succ]
      exact ih.deriv open_nonres
  unfold jet
  rw [iteratedDeriv_succ]
  exact (h.differentiableAt (open_nonres.mem_nhds hs)).hasDerivAt

theorem jet_bound (γ : ℝ) (q : ℂ) (l : ℕ) {σ : ℂ} (hs : Nonres σ) :
    ∃ r K M : ℝ, 0 < r ∧ ∀ w ∈ ball σ r, Nonres w ∧ Majorant (jet γ q l w) K M := by
  obtain ⟨r,K,M,hr,h⟩ := d_bound γ q hs
  have hr' : 0 < r/2 := by positivity
  refine ⟨r/2,K,(l.factorial : ℝ)*M/(r/2)^l,hr',?_⟩
  intro w hw
  have incl : closedBall w (r/2) ⊆ ball σ r := by
    intro z hz
    rw [mem_closedBall] at hz
    rw [mem_ball] at hw ⊢
    linarith [dist_triangle z w σ]
  obtain ⟨hw₀,hK,hM,_⟩ := h w (incl (mem_closedBall_self hr'.le))
  refine ⟨hw₀,hK,by positivity,?_⟩
  intro n
  have diff : DifferentiableOn ℂ (fun z => d γ q z n) (ball σ r) :=
    fun z hz => (d_diff γ q (h z hz).1 n).differentiableWithinAt
  apply (Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le l hr'
    (diff.diffContOnCl_ball incl) (fun z hz =>
      (h z (incl (sphere_subset_closedBall hz))).2.2.2 n)).trans
  exact le_of_eq (by ring)

theorem jet_maj (γ : ℝ) (q : ℂ) (l : ℕ) {σ : ℂ} (hs : Nonres σ) :
    ∃ K M, Majorant (jet γ q l σ) K M := by
  obtain ⟨_,K,M,hr,h⟩ := jet_bound γ q l hs
  exact ⟨K,M,(h _ (mem_ball_self hr)).2⟩




def seq (γ : ℝ) (q : ℂ) (l : ℕ) (σ : ℂ) : ℕ → ℕ → ℂ
 | 0 => jet γ q l σ
 | j+1 => D (seq γ q l σ j)

theorem seq_diff (γ : ℝ) (q : ℂ) (l : ℕ) {σ : ℂ} (hs : Nonres σ) (j n : ℕ) :
    HasDerivAt (fun w => seq γ q l w j n) (seq γ q (l+1) σ j n) σ := by
  induction j generalizing n with
  | zero => exact jet_diff γ q l hs n
  | succ j ih => exact (ih (n+1)).const_mul ((n:ℂ)+1)

theorem seq_bound (γ : ℝ) (q : ℂ) (l : ℕ) {σ : ℂ} (hs : Nonres σ) (j : ℕ) :
    ∃ r K M : ℝ, 0 < r ∧ ∀ w ∈ ball σ r, Nonres w ∧ Majorant (seq γ q l w j) K M := by
  induction j with
  | zero => exact jet_bound γ q l hs
  | succ j ih =>
    obtain ⟨r,K,M,hr,h⟩ := ih
    exact ⟨r,K,M*K,hr,fun w hw => ⟨(h w hw).1,(h w hw).2.diff⟩⟩

def G (γ : ℝ) (q : ℂ) (l j : ℕ) (σ z : ℂ) := series (seq γ q l σ j) z

theorem G_arg (γ : ℝ) (q : ℂ) (l j : ℕ) {σ : ℂ} (hs : Nonres σ) (z : ℂ) :
    HasDerivAt (G γ q l j σ) (G γ q l (j+1) σ z) z := by
  obtain ⟨_,_,_,hr,h⟩ := seq_bound γ q l hs j
  exact (h _ (mem_ball_self hr)).2.derivative z

theorem G_param (γ : ℝ) (q : ℂ) (l j : ℕ) {σ : ℂ} (hs : Nonres σ) (z : ℂ) :
    HasDerivAt (fun w => G γ q l j w z) (G γ q (l+1) j σ z) σ := by
  obtain ⟨r,K,M,hr,h⟩ := seq_bound γ q (l+1) hs j
  obtain ⟨_,_,_,ht,g⟩ := seq_bound γ q l hs j
  apply hasDerivAt_tsum_of_isPreconnected
    (g := fun n w => seq γ q l w j n * z^n)
    (g' := fun n w => seq γ q (l+1) w j n * z^n)
    (u := fun n => M * (K*‖z‖)^n / n.factorial)
    (y₀ := σ) _ isOpen_ball (convex_ball σ r).isPreconnected
    (fun n w hw => (seq_diff γ q l (h w hw).1 j n).mul_const _) _
    (mem_ball_self hr) ((g σ (mem_ball_self ht)).2.summable z) (mem_ball_self hr)
  · simpa only [← mul_div_assoc] using (Real.summable_pow_div_factorial (K*‖z‖)).mul_left M
  · intro n w hw
    rw [norm_mul,norm_pow]
    apply (mul_le_mul_of_nonneg_right ((h w hw).2.2.2 n) (by positivity)).trans
    rw [mul_pow]
    exact le_of_eq (by ring)

#print axioms HBL.V7.Original27.G_param
end HBL.V7.Original27

