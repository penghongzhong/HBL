module
public import HBL.V7.Original23Kernel
public import Mathlib.Topology.ContinuousMap.Compact

/-! Transfer of the uniform expansion to any bounded linear operator-valued row. -/
@[expose] public section
noncomputable section
open Set
namespace HBL.V7.Item23

abbrev I := Icc (1/4:ℝ) 4
abbrev W := C(I × I,ℝ)

lemma xpos {x : ℝ} (hx : x ∈ I) : 0 < x :=
  lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/4) hx.1

lemma xinv {x : ℝ} (hx : x ∈ I) : x⁻¹ ≤ 4 := by
  rw [← one_div,div_le_iff₀ (xpos hx)]
  linarith [hx.1]

lemma arg_mem {x : ℝ} (hx : x ∈ I) : arg x ∈ Icc 0 16 := by
  have h := xpos hx
  exact ⟨sq_nonneg _,(pow_le_pow_left₀ (by positivity) (xinv hx) 2).trans (by norm_num)⟩

lemma arg_cont : Continuous (fun x : I => arg x) :=
  (continuous_subtype_val.inv₀ (fun x => (xpos x.property).ne')).pow 2

def src (R : ℝ) : W where
  toFun := fun p => G (arg p.1) (arg p.2) (sizeParam R)
  continuous_toFun := by
    have h : ∀ x : I, 1+sizeParam R*arg x ≠ 0 := by
      intro x
      unfold sizeParam arg
      positivity
    unfold G
    apply Continuous.mul
    · exact (continuous_const.add (continuous_const.mul (arg_cont.comp continuous_fst))).rpow_const
        (fun x => .inl (h x.1))
    · exact (continuous_const.add (continuous_const.mul (arg_cont.comp continuous_snd))).rpow_const
        (fun x => .inl (h x.2))

def row (n : ℕ) : W where
  toFun := fun p => coeff n (arg p.1) (arg p.2)
  continuous_toFun := by
    simp_rw [coeff_formula]
    have h₁ : Continuous (fun p : I × I => arg p.1) := arg_cont.comp continuous_fst
    have h₂ : Continuous (fun p : I × I => arg p.2) := arg_cont.comp continuous_snd
    fun_prop

def rate (n : ℕ) (R : ℝ) := cost (n+1) (3/2) (3/2) 16 * (sizeParam R)^(n+1)

lemma rate_nn (n : ℕ) (R : ℝ) : 0 ≤ rate n R := by
  exact mul_nonneg (cost_nonneg _ (by norm_num) (by norm_num) (by norm_num))
    (pow_nonneg (sq_nonneg _) _)

theorem uniform (n : ℕ) (R : ℝ) :
    ‖src R - ∑ i ∈ Finset.range (n+1), sizeParam R ^ i • row i‖ ≤ rate n R := by
  apply (ContinuousMap.norm_le _ (rate_nn n R)).mpr
  intro p
  simp only [ContinuousMap.sub_apply,ContinuousMap.sum_apply,ContinuousMap.smul_apply,
    smul_eq_mul,Real.norm_eq_abs]
  exact expansion n (arg_mem p.1.property) (arg_mem p.2.property) (sq_nonneg _)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem operator (T : W →L[ℝ] E) (n : ℕ) (R : ℝ) :
    ‖T (src R) - ∑ i ∈ Finset.range (n+1), sizeParam R ^ i • T (row i)‖ ≤
      ‖T‖ * rate n R := by
  have H := (T.le_opNorm _).trans (mul_le_mul_of_nonneg_left (uniform n R) (norm_nonneg T))
  simpa only [map_sub,map_sum,map_smul] using H

abbrev Y := C(I,ℝ)

def atom (μ : ℝ) (h : ℕ) : Y where
  toFun := fun y => (y:ℝ)^μ * Real.log (y:ℝ)^h
  continuous_toFun := (continuous_subtype_val.rpow_const
    (fun y => .inl (xpos y.property).ne')).mul
      ((continuous_subtype_val.log (fun y => (xpos y.property).ne')).pow _)

def bin (R : ℝ) (l h : ℕ) : ℝ := (l.choose h : ℝ) * Real.log R^(l-h)
def powerLog (μ R : ℝ) (l : ℕ) := ∑ h ∈ Finset.range (l+1), bin R l h • atom μ h

theorem powerLog_scale (μ : ℝ) {R : ℝ} (hR : 0 < R) (l : ℕ) (y : I) :
    R^μ * powerLog μ R l y = (R*(y:ℝ))^μ * Real.log (R*(y:ℝ))^l := by
  have hy := xpos y.property
  simp only [powerLog,ContinuousMap.sum_apply,ContinuousMap.smul_apply,smul_eq_mul,
    atom,ContinuousMap.coe_mk,bin]
  rw [Real.mul_rpow hR.le hy.le, Real.log_mul hR.ne' hy.ne',add_comm (Real.log R),
    add_pow,Finset.mul_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

lemma powerLog_norm (μ : ℝ) {R : ℝ} (hR : 1 ≤ R) (l : ℕ) :
    ‖powerLog μ R l‖ ≤ (∑ h ∈ Finset.range (l+1), (l.choose h : ℝ)*‖atom μ h‖)
      * (1 + Real.log R)^l := by
  have ht := Real.log_nonneg hR
  unfold powerLog
  rw [Finset.sum_mul]
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro h _
  rw [norm_smul,Real.norm_eq_abs,bin,abs_of_nonneg (by positivity),mul_right_comm]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact (pow_le_pow_left₀ ht (by linarith : Real.log R ≤ 1+Real.log R) _).trans
    (pow_le_pow_right₀ (by linarith) (Nat.sub_le _ _))

theorem original23_corrected (T : W →ₗ[ℝ] (Y →ₗ[ℝ] E)) {L : ℝ}
    (hL : 0 ≤ L) (ht : ∀ w y, ‖T w y‖ ≤ L * ‖w‖ * ‖y‖) (n : ℕ) {R : ℝ}
    (hR : 1 ≤ R) (μ : ℝ) (l : ℕ) :
    ‖T (src R) (powerLog μ R l) -
      ∑ i ∈ Finset.range (n+1), sizeParam R ^ i •
        ∑ h ∈ Finset.range (l+1), bin R l h • T (row i) (atom μ h)‖ ≤
        (L * rate n R) *
        ((∑ h ∈ Finset.range (l+1), (l.choose h : ℝ)*‖atom μ h‖) * (1 + Real.log R)^l) := by
  let A := src R - ∑ i ∈ Finset.range (n+1), sizeParam R ^ i • row i
  have H := (ht A (powerLog μ R l)).trans
    (mul_le_mul (mul_le_mul_of_nonneg_left (uniform n R) hL)
      (powerLog_norm μ hR l) (norm_nonneg _) (mul_nonneg hL (rate_nn n R)))
  have he : T A (powerLog μ R l) = T (src R) (powerLog μ R l) -
      ∑ i ∈ Finset.range (n+1), sizeParam R ^ i •
        ∑ j ∈ Finset.range (l+1), bin R l j • T (row i) (atom μ j) := by
    simp only [A, LinearMap.sub_apply, LinearMap.sum_apply, LinearMap.smul_apply,
      map_sum,map_smul,map_sub]
    simp only [powerLog,map_sum,map_smul]
  rw [he] at H
  exact H

#print axioms powerLog_scale
#print axioms powerLog_norm
#print axioms original23_corrected
#print axioms uniform
#print axioms operator
end HBL.V7.Item23

