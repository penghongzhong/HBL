import HBL.V7.Original50Terminal
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.Deriv.Inv

/-! The actual three-dimensional ground state has a nonzero finite-energy gradient. -/
noncomputable section
open MeasureTheory Filter
namespace HBL.V7.Item50Bubble
open HBL.V7.Item50Energy HBL.V7.Item50Terminal

def ground (x : X) : ℂ := ((Real.sqrt (1 + ‖x‖^2))⁻¹ : ℝ)

theorem compute (x : X) :
    DifferentiableAt ℝ ground x ∧ ∀ i : Fin 3,
    grad ground x i = ((-x i / (Real.sqrt (1 + ‖x‖^2))^3 : ℝ) : ℂ) := by
  have hp : 0 < 1 + ‖x‖^2 := by positivity
  have hq : 0 < Real.sqrt (1+‖x‖^2) := Real.sqrt_pos_of_pos hp
  have ha := (((hasStrictFDerivAt_norm_sq x).hasFDerivAt).const_add (1:ℝ)).sqrt hp.ne'
  have hb := (hasDerivAt_inv hq.ne').comp_hasFDerivAt x ha
  have hc := Complex.ofRealCLM.hasFDerivAt.comp x hb
  refine ⟨hc.differentiableAt,fun i => ?_⟩
  change fderiv ℝ ground x (EuclideanSpace.basisFun (Fin 3) ℝ i) = _
  have hd : fderiv ℝ ground x = _ := hc.fderiv
  rw [hd]
  simp only [ContinuousLinearMap.comp_apply,smul_apply,smul_eq_mul,
    innerSL_apply_apply, EuclideanSpace.inner_basisFun_real,
    Complex.ofRealCLM_apply, Complex.ofReal_inj]
  rw [two_smul]
  field_simp
  ring

theorem grad_square (x : X) : ‖grad ground x‖^2 = ‖x‖^2 / (1+‖x‖^2)^3 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp_rw [(compute x).2, Complex.norm_real, Real.norm_eq_abs, sq_abs, div_pow,
    neg_sq, show (Real.sqrt (1+‖x‖^2)^3)^2 = (1+‖x‖^2)^3 by
      rw [← pow_mul, Nat.mul_comm, pow_mul, Real.sq_sqrt (by positivity)]]
  rw [← Finset.sum_div, ← EuclideanSpace.real_norm_sq_eq]

theorem bounded : MemLp (grad ground) 2 (volume : Measure X) := by
  have hc : Continuous (grad ground) := by
    rw [show grad ground = (fun x : X => WithLp.toLp 2
      (fun i : Fin 3 => ((-x i / (Real.sqrt (1 + ‖x‖^2))^3 : ℝ) : ℂ))) by
        ext x i; exact (compute x).2 i]
    fun_prop (disch := intro x; positivity)
  apply (memLp_two_iff_integrable_sq_norm hc.aestronglyMeasurable).2
  have hi := integrable_rpow_neg_one_add_norm_sq (μ := (volume : Measure X)) (r := 4)
    (by norm_num [X])
  refine hi.mono' (hc.norm.pow 2).aestronglyMeasurable (Eventually.of_forall fun x => ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _), grad_square,show -(4:ℝ)/2 = -(2:ℝ) by norm_num,
    Real.rpow_neg (by positivity),Real.rpow_two]
  have hp : 0 < 1 + ‖x‖^2 := by positivity
  field_simp
  linarith

theorem profile : Differentiable ℝ ground ∧ ∃ W : H, W ≠ 0 ∧ ∀ᵐ x : X, W x = grad ground x := by
  have hw := bounded.coeFn_toLp
  refine ⟨fun x => (compute x).1, bounded.toLp _, ?_, hw⟩
  intro h
  rw [h] at hw
  obtain ⟨x,hx,hz,he⟩ := ((Measure.ae_ne (volume : Measure X) 0).and
    ((Lp.coeFn_zero E 2 (volume : Measure X)).and hw)).exists
  have hn := norm_pos_iff.mpr hx
  have hg : 0 < ‖grad ground x‖^2 := by rw [grad_square]; positivity
  rw [← he,hz] at hg
  simp at hg

#print axioms compute
#print axioms grad_square
#print axioms bounded
#print axioms profile
end HBL.V7.Item50Bubble
