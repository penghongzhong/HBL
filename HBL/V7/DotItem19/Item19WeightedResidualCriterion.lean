import HBL.V7.DotItem19.Item19ExactWeightedGreen
import HBL.V7.DotItem19.Item19QuadraticLogResidual
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

noncomputable section
open Set MeasureTheory Filter
open scoped Topology
namespace HBL.V7.Item19
open HBL.Modulation.AffineTail HBL.Modulation.Monopole

theorem cubic_tail_weightedL2_le_two (F : ℝ → ℝ) (hF : Measurable F)
    (hlocal : ∀ R > 0, ∃ K : ℝ, 0 ≤ K ∧ ∀ r, 0 < r → r ≤ R → |F r| ≤ K)
    (c : ℝ) (hTail : Tendsto (fun r => r^3*F r) atTop (𝓝 c))
    (σ : ℝ) (hs : σ ≤ 2) : InWeightedL2 σ F := by
  unfold InWeightedL2 halfLineMeasure
  have hW : Continuous (affineJapaneseWeight σ) := by
    unfold affineJapaneseWeight
    have ht : Continuous (fun r : ℝ => 1+r^2) := by fun_prop
    exact ht.rpow_const fun r => Or.inl (by positivity)
  have hm : AEStronglyMeasurable (fun r => affineJapaneseWeight σ r*F r) (volume.restrict (Ioi (0:ℝ))) :=
    (hW.measurable.mul hF).aestronglyMeasurable
  apply (memLp_two_iff_integrable_sq hm).2
  have he : ∀ᶠ r : ℝ in atTop, ‖r^3*F r‖ < |c|+1 :=
    hTail.norm.eventually (eventually_lt_nhds (by simp))
  obtain ⟨R0,hR0⟩ := eventually_atTop.1 he
  let R := max 1 R0
  have hR : 0 < R := zero_lt_one.trans_le (le_max_left _ _)
  obtain ⟨K,hK,hKB⟩ := hlocal R hR
  let M := max ((1+R^2)^3*K^2) (8*(|c|+1)^2)
  let major := fun r : ℝ => M * (1+r^2)⁻¹
  have hMi : Integrable major := integrable_inv_one_add_sq.const_mul M
  refine hMi.integrableOn.mono' ?_ ?_
  · exact (hm.pow 2)
  · filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioi] with r hr
    have hrp : 0 < r := hr
    have hb : 0 ≤ affineJapaneseWeight σ r := by unfold affineJapaneseWeight; positivity
    have hw : affineJapaneseWeight σ r ≤ 1+r^2 := by
      unfold affineJapaneseWeight
      nth_rw 2 [← Real.rpow_one (1+r^2)]
      exact Real.rpow_le_rpow_of_exponent_le (by nlinarith [sq_nonneg r]) (by linarith)
    have heq : (affineJapaneseWeight σ r * F r)^2 ≤ (1+r^2)^2 * (F r)^2 := by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hb hw 2) (sq_nonneg _)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    refine heq.trans ?_
    show (1+r^2)^2 * F r^2 ≤ M*(1+r^2)⁻¹
    rw [← div_eq_mul_inv]
    apply (le_div_iff₀ (by positivity : 0 < 1+r^2)).2
    rw [show (1+r^2)^2*F r^2*(1+r^2)=(1+r^2)^3*F r^2 by ring]
    by_cases hrR : r ≤ R
    · have hR2 : r^2 ≤ R^2 := pow_le_pow_left₀ hrp.le hrR 2
      have hf := pow_le_pow_left₀ (abs_nonneg _) (hKB r hrp hrR) 2
      rw [sq_abs] at hf
      exact (mul_le_mul (pow_le_pow_left₀ (by positivity) (by linarith) 3)
        hf (sq_nonneg _) (by positivity)).trans (le_max_left _ _)
    · have h1 : 1 ≤ r := (le_max_left _ _).trans (le_of_lt (lt_of_not_ge hrR))
      have hR0r : R0 ≤ r := (le_max_right _ _).trans (le_of_lt (lt_of_not_ge hrR))
      have hg := (hR0 r hR0r).le
      rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (by positivity : 0 ≤ r^3)] at hg
      have hp := pow_le_pow_left₀ (by positivity : 0 ≤ r^3*|F r|) hg 2
      rw [mul_pow,sq_abs] at hp
      have hpow : (1+r^2)^3 ≤ 8*(r^3)^2 := by
        have hb' : 1 ≤ r^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr h1) hrp.le]
        have haux := pow_le_pow_left₀ (by positivity : 0 ≤ 1+r^2) (show 1+r^2 ≤ 2*r^2 by linarith) 3
        convert haux using 1
        ring
      calc
        _ ≤ (8*(r^3)^2)*F r^2 := mul_le_mul_of_nonneg_right hpow (sq_nonneg _)
        _ = 8*((r^3)^2*F r^2) := by ring
        _ ≤ 8*(|c|+1)^2 := mul_le_mul_of_nonneg_left hp (by norm_num)
        _ ≤ M := le_max_right _ _

#print axioms cubic_tail_weightedL2_le_two
end HBL.V7.Item19
