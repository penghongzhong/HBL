import HBL.V7.MultipoleTwoRadius
import HBL.V7.MultipoleZeroRatio
import Mathlib.Tactic

/-!
Endpoint m=0 and the complete angular power series on separated radii.
The zero endpoint is evaluated on the actual sphere, not by total division.
-/
noncomputable section
open Set MeasureTheory Filter Topology
namespace HBL.V7.TwoRadius
open HBL.V7.Multipole HBL.V7.EulerTail HBL.V7.Spherical
open HBL.Modulation.AffineTail

theorem angular_zero_radius (M : ℝ) :
    angularIntegral axis M 0 = 4*Real.pi*(M⁻¹)^2 := by
  have he : (fun ω : S2 => pointKernel axis M 0 ω) =
      fun _ : S2 => (M⁻¹)^2 := by
    funext ω
    unfold pointKernel
    rw [zero_smul,sub_zero,norm_smul,axis_norm,mul_one,Real.norm_eq_abs,
      inv_pow, sq_abs, ← inv_pow]
  unfold angularIntegral
  rw [he,integral_const,surface_mass,smul_eq_mul]

theorem angular_series (M m : ℝ) (hm : 0 ≤ m) (hlt : m < M) :
    HasSum (fun n : ℕ => (4*Real.pi)*(M⁻¹)^2* (coeff n*(m/M)^(2*n)))
      (angularIntegral axis M m) := by
  have hM : 0 < M := hm.trans_lt hlt
  rcases hm.eq_or_lt with hz | hp
  · subst m
    rw [angular_zero_radius]
    convert (hasSum_single (f := fun n : ℕ =>
      (4*Real.pi)*(M⁻¹)^2*(coeff n*(0/M)^(2*n))) 0 (fun n hn => by
        have hpow : 2*n ≠ 0 := by omega
        simp [zero_pow hpow])) using 1
    norm_num [coeff]
  · have hz : 0 < m/M := div_pos hp hM
    have hz1 : m/M < 1 := (div_lt_one hM).2 hlt
    have h := (normalized_series (m/M) (by rwa [abs_of_pos hz]) hz.ne').mul_left
      ((4*Real.pi)*(M⁻¹)^2)
    rw [explicit_angular_kernel M m hM hp hlt.ne']
    change HasSum (fun n : ℕ => (4*Real.pi)*(M⁻¹)^2*(coeff n*(m/M)^(2*n)))
      ((2*Real.pi/(M*m))*hartreeRadialLog M m)
    rw [radial_log_ratio M m hM hp hlt]
    convert h using 1
    field_simp [hM.ne',hp.ne']
    ring

theorem angular_series_absolute (M m : ℝ) (hm : 0 ≤ m) (hlt : m < M) :
    Summable (fun n : ℕ => ‖(4*Real.pi)*(M⁻¹)^2*(coeff n*(m/M)^(2*n))‖) := by
  have hs := (angular_series M m hm hlt).summable
  apply hs.congr
  intro n
  have hM : 0 < M := hm.trans_lt hlt
  have h : 0 ≤ (4*Real.pi)*(M⁻¹)^2*(coeff n*(m/M)^(2*n)) :=
    mul_nonneg (by positivity) (mul_nonneg (by unfold coeff; positivity)
      (pow_nonneg (div_nonneg hm hM.le) _))
  exact (Real.norm_of_nonneg h).symm

theorem angularRemainder_zero (N : ℕ) (M : ℝ) :
    angularRemainder N M 0 = 0 := by
  unfold angularRemainder
  rw [angular_zero_radius,zero_div,partialSum_zero,mul_one,sub_self]

theorem iterR_zero_line (l : ℕ) (f : ℝ → ℝ → ℝ) (h : ∀ M, f M 0 = 0) :
    ∀ M, iterR l f M 0 = 0 := by
  cases l with
  | zero => exact h
  | succ l =>
    intro M
    change 0 * deriv (fun x => iterR l f M x) 0 = 0
    exact zero_mul _

theorem iterL_zero_line (j : ℕ) (f : ℝ → ℝ → ℝ) (h : ∀ M, f M 0 = 0) :
    ∀ M, iterL j f M 0 = 0 := by
  induction j with
  | zero => exact h
  | succ j ih =>
    intro M
    change M*deriv (fun x => iterL j f x 0) M = 0
    have he : (fun x => iterL j f x 0) = fun _ : ℝ => (0:ℝ) := funext ih
    rw [he,deriv_const,mul_zero]

theorem angular_iterEuler_zero (N j l : ℕ) (M : ℝ) :
    iterL j (iterR l (angularRemainder N)) M 0 = 0 :=
  iterL_zero_line j _ (iterR_zero_line l _ (angularRemainder_zero N)) M

theorem angular_Euler_remainder_nonneg (N j l : ℕ) (θ : ℝ)
    (hθ : 0 < θ) (hθ1 : θ < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ M m : ℝ, 0 ≤ m → m < M → m/M ≤ θ →
      |iterL j (iterR l (angularRemainder N)) M m| ≤
        C*(M⁻¹)^2*(m/M)^(2*N+2) := by
  obtain ⟨C,hC,h⟩ := angular_Euler_remainder_bound N j l θ hθ hθ1
  refine ⟨C,hC,?_⟩
  intro M m hm hlt hz
  rcases hm.eq_or_lt with hzero | hp
  · subst m
    rw [angular_iterEuler_zero,abs_zero]
    positivity
  · exact h M m hp hlt hz

/-- A single positive constant can be chosen for every j+l<=J.
This finite-order consolidation does not restrict either radius. -/
theorem uniform_finite_orders {α : Type*} (J : ℕ)
    (domain : α → Prop) (F : ℕ → ℕ → α → ℝ) (E : α → ℝ)
    (hE : ∀ x, domain x → 0 ≤ E x)
    (h : ∀ j l : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ x, domain x → |F j l x| ≤ C*E x) :
    ∃ C : ℝ, 0 < C ∧ ∀ j l : ℕ, j+l ≤ J →
      ∀ x, domain x → |F j l x| ≤ C*E x := by
  classical
  choose c hc hb using h
  let S := Finset.range (J+1) ×ˢ Finset.range (J+1)
  let C := 1+∑ p ∈ S, c p.1 p.2
  have hsum : 0 ≤ ∑ p ∈ S,c p.1 p.2 :=
    Finset.sum_nonneg (fun p _ => (hc p.1 p.2).le)
  refine ⟨C,by dsimp [C]; linarith,?_⟩
  intro j l hjl x hx
  have hm : (j,l) ∈ S := by
    simp only [S,Finset.mem_product,Finset.mem_range]
    omega
  have hle : c j l ≤ ∑ p ∈ S,c p.1 p.2 :=
    Finset.single_le_sum (f := fun p : ℕ × ℕ => c p.1 p.2)
      (fun p _ => (hc p.1 p.2).le) hm
  have hc' : c j l ≤ C := by dsimp [C]; linarith
  exact (hb j l x hx).trans (mul_le_mul_of_nonneg_right hc' (hE x hx))

#print axioms angular_zero_radius
#print axioms angular_series
#print axioms angular_series_absolute
#print axioms angular_iterEuler_zero
#print axioms angular_Euler_remainder_nonneg
#print axioms uniform_finite_orders
end HBL.V7.TwoRadius
