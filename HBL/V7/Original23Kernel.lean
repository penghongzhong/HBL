module
public import HBL.V7.Original23Taylor
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Data.Nat.Choose.Sum

/-! Exact scaling for the radial kernel and closed coefficients at every order. -/
@[expose] public section
noncomputable section
open Set
namespace HBL.V7.Item23

def rising : ℕ → ℝ → ℝ
  | 0, _ => 1
  | n+1, a => a * rising n (a+1)

def derivCoef (a u : ℝ) (n : ℕ) := (-u)^n * rising n a

lemma jet_zero (n : ℕ) (a b u v : ℝ) :
    jet n a b u v 0 = ∑ i ∈ Finset.range (n+1), (n.choose i : ℝ) *
      (derivCoef a u i * derivCoef b v (n-i)) := by
  induction n generalizing a b with
  | zero => simp [jet,derivCoef,rising]
  | succ n ih =>
    rw [jet, ih, ih, Finset.sum_choose_succ_mul
      (fun i j => derivCoef a u i * derivCoef b v j) n,add_comm]
    rw [Finset.mul_sum,Finset.mul_sum]
    congr 1
    · refine Finset.sum_congr rfl ?_
      intro i hi
      have hi' := Finset.mem_range.mp hi
      rw [show n+1-i = n-i+1 by omega]
      unfold derivCoef
      rw [pow_succ (-v),rising]
      ring
    · refine Finset.sum_congr rfl ?_
      intro i _
      unfold derivCoef
      rw [pow_succ (-u),rising]
      ring

theorem coeff_formula (n : ℕ) (u v : ℝ) :
    coeff n u v = (-1 : ℝ)^n * ∑ i ∈ Finset.range (n+1),
      rising i (3/2) * rising (n-i) (3/2) / (i.factorial * ((n-i).factorial : ℝ)) *
        u^i * v^(n-i) := by
  rw [coeff,jet_zero,div_eq_mul_inv,Finset.sum_mul,Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro i hi
  have h : i ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
  have h₀ : (n.factorial : ℝ) ≠ 0 := by positivity
  have h₁ : (i.factorial : ℝ) ≠ 0 := by positivity
  have h₂ : ((n-i).factorial : ℝ) ≠ 0 := by positivity
  have hm : (n.choose i : ℝ) * i.factorial * (n-i).factorial = n.factorial :=
    by exact_mod_cast Nat.choose_mul_factorial_mul_factorial h
  have hs : (-1:ℝ)^n = (-1:ℝ)^i * (-1:ℝ)^(n-i) :=
    by rw [← pow_add,Nat.add_sub_of_le h]
  unfold derivCoef
  rw [neg_eq_neg_one_mul u,neg_eq_neg_one_mul v,mul_pow,mul_pow,hs]
  field_simp
  linear_combination u^i * v^(n-i) *
    rising i (3/2) * rising (n-i) (3/2) * hm

def hartreeKappa : ℝ := 3 / Real.pi^2
def bubble (r : ℝ) := (Real.sqrt (1+r^2))⁻¹
def hartreeRadialLog (r s : ℝ) := Real.log ((r+s)/|r-s|)
def hartreeKernel (r s : ℝ) :=
  8 * Real.pi * hartreeKappa * bubble r^3 * bubble s^3 * Real.log ((r+s)/|r-s|)

def arg (x : ℝ) := x⁻¹^2
def sizeParam (R : ℝ) := R⁻¹^2
def base (x y : ℝ) :=
  8 * Real.pi * hartreeKappa * x⁻¹^3 * y⁻¹^3 * hartreeRadialLog x y

lemma scaled_bubble {R x : ℝ} (hR : 0 < R) (hx : 0 < x) :
    R^3 * bubble (R*x)^3 = x⁻¹^3 * (1 + sizeParam R*arg x)^(-(3/2 : ℝ)) := by
  have he : 1+(R*x)^2 = (R*x)^2 * (1+sizeParam R*arg x) := by
    unfold sizeParam arg
    field_simp
    ring
  have hp : 0 < 1+sizeParam R*arg x := by unfold sizeParam arg; positivity
  have hpw : (1+sizeParam R*arg x)^(-(3/2 : ℝ)) =
      (Real.sqrt (1+sizeParam R*arg x))⁻¹^3 := by
    rw [Real.rpow_neg hp.le,Real.sqrt_eq_rpow,inv_pow,← Real.rpow_mul_natCast hp.le]
    norm_num
  rw [hpw]
  unfold bubble
  rw [he,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (mul_pos hR hx).le]
  field_simp

theorem scaled_kernel {R x y : ℝ} (hR : 0 < R) (hx : 0 < x) (hy : 0 < y) :
    R^6 * hartreeKernel (R*x) (R*y) = base x y * G (arg x) (arg y) (sizeParam R) := by
  have hlog : (R*x+R*y)/|R*x-R*y| = (x+y)/|x-y| := by
    rw [← mul_add,← mul_sub,abs_mul,abs_of_pos hR,mul_div_mul_left _ _ hR.ne']
  unfold hartreeKernel base hartreeRadialLog G
  rw [hlog]
  rw [show R^6 * (8*Real.pi*hartreeKappa * bubble (R*x)^3 * bubble (R*y)^3 *
       Real.log ((x+y)/|x-y|)) = 8*Real.pi*hartreeKappa *
       (R^3 * bubble (R*x)^3) * (R^3 * bubble (R*y)^3) * Real.log ((x+y)/|x-y|) by ring]
  rw [scaled_bubble hR hx,scaled_bubble hR hy]
  ring

#print axioms coeff_formula
#print axioms scaled_bubble
#print axioms scaled_kernel
end HBL.V7.Item23

