import HBL.V7.DotItem19.Item19WeightedResidualCriterion
import HBL.V7.DotItem19.Item19OriginalResidualTail
import Mathlib.MeasureTheory.Integral.Prod

noncomputable section
open Set MeasureTheory Filter
open scoped Topology ContDiff
namespace HBL.V7.Item19
open HBL.Modulation HBL.Modulation.AffineTail HBL.Modulation.Monopole HBL.V7.Item16Reuse

theorem quadraticLog_source_original_inWeightedL2 (χ : ℝ → ℝ) (hχ : ContDiff ℝ 2 χ)
    (hzero : ∀ r ≤ 1, χ r = 0) (hfar : ∀ r ≥ 2, χ r = 1) (om σ : ℝ) (hs : σ ≤ 2) :
    InWeightedL2 σ (quadraticLogResidual χ om) := by
  let b := quadraticLogProfile χ om
  have hb : ContDiff ℝ 2 b := quadraticLogProfile_contDiff χ hχ hzero om
  have h0 := hb.continuous
  let localPart := fun r => om*resonanceMinus r + deriv (deriv b) r + 3*potential r*b r
  have hDer : ContDiff ℝ 1 (deriv b) :=
    (contDiff_succ_iff_deriv.mp (show ContDiff ℝ (1+1) b from hb)).2.2
  have hRes : Continuous resonanceMinus := by
    exact continuous_id.mul bubble_contDiff_infty.continuous
  have hV : Continuous potential := by
    unfold potential
    exact continuous_const.div (by fun_prop) (fun r => by positivity)
  have hLocal : Continuous localPart :=
    ((hRes.const_mul om).add hDer.continuous_deriv_one).add ((hV.const_mul 3).mul h0)
  have hk : Measurable (fun p : ℝ × ℝ => hartreeKernel p.1 p.2 * b p.2) := by
    have hb1 := h0.measurable
    have hb2 := bubble_contDiff_infty.continuous.measurable
    unfold hartreeKernel
    measurability
  have hT : Measurable (nonlocalApply b) :=
    (hk.stronglyMeasurable.integral_prod_right' (ν := halfLineMeasure)).measurable
  have hre (r : ℝ) : quadraticLogResidual χ om r = localPart r + nonlocalApply b r := by
    unfold quadraticLogResidual hPlusApply localPart b
    ring
  apply cubic_tail_weightedL2_le_two _ _ _ _
    (quadraticLogResidual_exact_cubic_limit χ hχ hzero hfar om) σ hs
  · rw [show quadraticLogResidual χ om = fun r => localPart r + nonlocalApply b r from funext hre]
    exact hLocal.measurable.add hT
  · intro R hR
    obtain ⟨B,hB,hBd⟩ := ((isCompact_Icc (a:=(0:ℝ)) (b:=R)).image hLocal).isBounded.exists_pos_norm_le
    obtain ⟨M,hM,hEnv⟩ := quadraticLogProfile_p2_envelope χ hχ hzero hfar om
    have hc : 0 ≤ original16BoundConstant := by unfold original16BoundConstant hartreeKappa; positivity
    refine ⟨B+original16BoundConstant*M,add_nonneg hB.le (mul_nonneg hc hM),?_⟩
    intro r hr hrR
    have hloc : |localPart r| ≤ B := hBd (localPart r) ⟨r,⟨hr.le,hrR⟩,rfl⟩
    obtain ⟨hsmall,hbig⟩ := original16_actual_operator_bounds b h0.measurable.aemeasurable M r hM hr hEnv
    have hN : |nonlocalApply b r| ≤ original16BoundConstant*M := by
      by_cases h1 : r ≤ 1
      · exact (hsmall h1).trans (by simpa using mul_le_mul_of_nonneg_left h1 (mul_nonneg hc hM))
      · have h1' : 1 ≤ r := le_of_lt (lt_of_not_ge h1)
        have hh : r⁻¹ ≤ 1 := (inv_le_one₀ hr).2 h1'
        have hi := pow_le_pow_left₀ (inv_nonneg.mpr hr.le) hh 3
        exact (hbig h1').trans (by simpa using mul_le_mul_of_nonneg_left hi (mul_nonneg hc hM))
    rw [hre]
    exact (abs_add_le _ _).trans (add_le_add hloc hN)

#print axioms quadraticLog_source_original_inWeightedL2
end HBL.V7.Item19
