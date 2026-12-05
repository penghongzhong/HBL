import HBL.HartreeKernelShortRange
import Mathlib.Tactic

/-! The logarithmic majorant in v7 Lemma 2.3, including both local
integrability conclusions for every positive fixed radius.
The logarithm at the diagonal is totalized at one point of measure zero. -/

noncomputable section
open Set MeasureTheory
namespace HBL.V7.Diagonal
open HBL.Modulation.AffineTail

def majorant (r x : ℝ) : ℝ :=
  (kernelBracket (max r x))⁻¹ ^ 6 *
    (1 + |Real.log (|r-x| / max r x)|)

theorem majorant_symm (r x : ℝ) : majorant r x = majorant x r := by
  unfold majorant
  rw [max_comm r x, abs_sub_comm r x]

theorem majorant_nonneg (r x : ℝ) : 0 ≤ majorant r x := by
  unfold majorant
  positivity

theorem majorant_measurable (r : ℝ) : Measurable (majorant r) := by
  unfold majorant kernelBracket
  measurability

theorem gap_log_le_radial (r x : ℝ) (hr : 0 < r) (hx : 0 < x) :
    |Real.log (|r-x| / max r x)| ≤ hartreeRadialLog r x := by
  by_cases h : r = x
  · subst x
    simp [hartreeRadialLog]
  have hd : 0 < |r-x| := abs_pos.mpr (sub_ne_zero.mpr h)
  have hM : 0 < max r x := lt_max_of_lt_left hr
  have hdM : |r-x| ≤ max r x := by
    rcases le_total r x with hle | hle
    · rw [abs_of_nonpos (sub_nonpos.mpr hle), max_eq_right hle]
      linarith
    · rw [abs_of_nonneg (sub_nonneg.mpr hle), max_eq_left hle]
      linarith
  have hq : |r-x| / max r x ≤ 1 :=
    (div_le_iff₀ hM).2 (by simpa using hdM)
  rw [abs_of_nonpos (Real.log_nonpos (div_nonneg hd.le hM.le) hq),
    Real.log_div hd.ne' hM.ne', hartreeRadialLog,
    Real.log_div (by positivity : r+x ≠ 0) hd.ne']
  have hle : max r x ≤ r+x := max_le (by linarith) (by linarith)
  linarith [Real.log_le_log hM hle]

theorem bracket_inv_le_one (r : ℝ) :
    (kernelBracket r)⁻¹ ≤ 1 := by
  have h : 1 ≤ kernelBracket r := by
    unfold kernelBracket
    simpa only [Real.sqrt_one] using
      Real.sqrt_le_sqrt (show (1 : ℝ) ≤ 1+r^2 by nlinarith [sq_nonneg r])
  rw [← one_div]
  exact (div_le_iff₀ (kernelBracket_pos r)).2 (by simpa using h)

theorem majorant_le_one_add_log (r x : ℝ) :
    majorant r x ≤ 1 + |Real.log (|r-x| / max r x)| := by
  unfold majorant
  have hb : (kernelBracket (max r x))⁻¹ ^ 6 ≤ 1 :=
    pow_le_one₀ (inv_nonneg.mpr (kernelBracket_pos (max r x)).le) (bracket_inv_le_one _)
  calc
    _ ≤ 1 * (1 + |Real.log (|r-x| / max r x)|) :=
      mul_le_mul_of_nonneg_right hb (by positivity)
    _ = _ := one_mul _

theorem inverse_sqrt_le_diagonal (y : ℝ) :
    (Real.sqrt |y|)⁻¹ ≤ 1 + diagonalSqrtKernel y := by
  by_cases h : |y| < 1
  · rw [diagonalSqrtKernel, ite_eq_left h]
    linarith
  · rw [diagonalSqrtKernel, ite_eq_right h, add_zero]
    have hs : 1 ≤ Real.sqrt |y| := by
      simpa only [Real.sqrt_one] using
        Real.sqrt_le_sqrt (le_of_not_gt h)
    rw [← one_div]
    exact (div_le_iff₀ (lt_of_lt_of_le zero_lt_one hs)).2 (by simpa using hs)

theorem majorant_square_bound {r B x : ℝ}
    (hr : 0 < r) (hx : 0 < x) (hxB : x ≤ B) :
    majorant r x ^ 2 ≤
      2 + 32 * (Real.sqrt r + Real.sqrt B) * (1 + diagonalSqrtKernel (x-r)) := by
  let z := |Real.log (|r-x| / max r x)|
  have hz : 0 ≤ z := abs_nonneg _
  have hL : 0 ≤ hartreeRadialLog r x := hartreeRadialLog_nonneg r x hr hx
  have hlog : z ≤ hartreeRadialLog r x := gap_log_le_radial r x hr hx
  have hsq : z^2 ≤ hartreeRadialLog r x ^ 2 := pow_le_pow_left₀ hz hlog 2
  have hmajor : majorant r x ≤ 1+z := majorant_le_one_add_log r x
  have hfirst : majorant r x ^ 2 ≤ (1+z)^2 :=
    pow_le_pow_left₀ (majorant_nonneg r x) hmajor 2
  have hS := hartreeRadialLog_sq_sqrt_bound r x hr hx
  have hS' : hartreeRadialLog r x ^ 2 ≤
      16*(Real.sqrt r+Real.sqrt B)*(1+diagonalSqrtKernel (x-r)) := by
    have ha : 16*(Real.sqrt r+Real.sqrt x) ≤
        16*(Real.sqrt r+Real.sqrt B) := by
      linarith [Real.sqrt_le_sqrt hxB]
    have hb := inverse_sqrt_le_diagonal (x-r)
    rw [show |x-r| = |r-x| from abs_sub_comm x r] at hb
    exact hS.trans (mul_le_mul ha hb (by positivity) (by positivity))
  nlinarith [sq_nonneg (z-1)]

theorem majorant_square_integrableOn (r B : ℝ) (hr : 0 < r) :
    IntegrableOn (fun x => majorant r x ^ 2) (Ioo 0 B) := by
  have hdiag : Integrable (fun x => diagonalSqrtKernel (x-r)) :=
    diagonalSqrtKernel_integrable.comp_sub_right r
  have hconst : IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Ioo 0 B) :=
    integrableOn_const (by simp)
  have htwo : IntegrableOn (fun _ : ℝ => (2 : ℝ)) (Ioo 0 B) :=
    integrableOn_const (by simp)
  have hg : IntegrableOn
      (fun x => 2 + 32*(Real.sqrt r+Real.sqrt B)*(1+diagonalSqrtKernel (x-r)))
      (Ioo 0 B) :=
    htwo.add ((hconst.add hdiag.integrableOn).const_mul _)
  refine hg.mono' ((majorant_measurable r).pow_const 2).aestronglyMeasurable.restrict ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  exact majorant_square_bound hr hx.1 hx.2.le

theorem majorant_integrableOn (r B : ℝ) (hr : 0 < r) :
    IntegrableOn (majorant r) (Ioo 0 B) := by
  have hconst : IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Ioo 0 B) :=
    integrableOn_const (by simp)
  have hg := hconst.add (majorant_square_integrableOn r B hr)
  refine hg.mono' (majorant_measurable r).aestronglyMeasurable.restrict ?_
  filter_upwards with x
  rw [Real.norm_eq_abs, abs_of_nonneg (majorant_nonneg r x)]
  change majorant r x ≤ 1 + majorant r x ^ 2
  nlinarith [sq_nonneg (majorant r x - 1/2)]

/-- Exact statement with one explicit positive constant and local
integrability in each positive half-line variable. -/
theorem near_diagonal_environment :
    ∃ C : ℝ, 0 < C ∧
      (∀ r x : ℝ, 0 < r → 0 < x → max r x ≤ 2*min r x →
        |hartreeKernel r x| ≤ C * majorant r x) ∧
      (∀ r B : ℝ, 0 < r →
        IntegrableOn (majorant r) (Ioo 0 B) ∧
        IntegrableOn (fun x => majorant r x ^ 2) (Ioo 0 B) ∧
        IntegrableOn (fun x => majorant x r) (Ioo 0 B) ∧
        IntegrableOn (fun x => majorant x r ^ 2) (Ioo 0 B)) := by
  let C := 8 * |8 * Real.pi * hartreeKappa|
  have hC : 0 < C := by
    unfold C hartreeKappa
    positivity
  refine ⟨C,hC,?_,?_⟩
  · intro r x hr hx hnear
    unfold majorant C
    calc
      _ ≤ (8 * |8 * Real.pi * hartreeKappa|) *
          (kernelBracket (max r x))⁻¹ ^ 6 *
          (1 + |Real.log (|r-x| / max r x)|) :=
        hartreeKernel_diagonal r x hr hx hnear
      _ = _ := by ring
  · intro r B hr
    refine ⟨majorant_integrableOn r B hr, majorant_square_integrableOn r B hr, ?_, ?_⟩
    · have he : (fun x => majorant x r) = majorant r := funext fun x => majorant_symm x r
      rw [he]
      exact majorant_integrableOn r B hr
    · have he : (fun x => majorant x r ^ 2) = (fun x => majorant r x ^ 2) :=
        funext fun x => congrArg (fun y : ℝ => y^2) (majorant_symm x r)
      rw [he]
      exact majorant_square_integrableOn r B hr

#print axioms gap_log_le_radial
#print axioms majorant_square_bound
#print axioms majorant_square_integrableOn
#print axioms majorant_integrableOn
#print axioms near_diagonal_environment

end HBL.V7.Diagonal
