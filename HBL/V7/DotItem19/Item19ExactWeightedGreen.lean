import HBL.WeightedSourceGreen
import HBL.WeightedFreeGreen

noncomputable section
open Set MeasureTheory HBL.L2Kernel
namespace HBL.Modulation.Monopole
open HBL.Modulation.AffineTail

def exactWeightedGreenKernel (sigma r rho : ℝ) : ℝ :=
  min r rho * affineJapaneseDecay sigma r * affineJapaneseDecay sigma rho

theorem exactWeightedGreenKernel_uncurry_continuous (sigma : ℝ) :
    Continuous (Function.uncurry (exactWeightedGreenKernel sigma)) := by
  unfold exactWeightedGreenKernel Function.uncurry
  exact ((continuous_fst.min continuous_snd).mul
    ((affineJapaneseDecay_continuous sigma).comp continuous_fst)).mul
    ((affineJapaneseDecay_continuous sigma).comp continuous_snd)

theorem exactWeightedGreenKernel_sq_le
    (sigma : ℝ) {r rho : ℝ} (hr : 0 < r) (hrho : 0 < rho) :
    exactWeightedGreenKernel sigma r rho ^ 2 ≤
      weightedSourceMajorant sigma r * weightedSourceMajorant sigma rho := by
  have hmin := min_sq_le_mul_of_pos hr hrho
  have hn : 0 ≤ affineJapaneseDecay sigma r ^ 2 * affineJapaneseDecay sigma rho ^ 2 :=
    mul_nonneg (sq_nonneg _) (sq_nonneg _)
  unfold exactWeightedGreenKernel weightedSourceMajorant
  rw [abs_of_pos hr,abs_of_pos hrho]
  calc
    _ = min r rho ^ 2 *
        (affineJapaneseDecay sigma r ^ 2 * affineJapaneseDecay sigma rho ^ 2) := by ring
    _ ≤ (r*rho) * (affineJapaneseDecay sigma r ^ 2 * affineJapaneseDecay sigma rho ^ 2) :=
      mul_le_mul_of_nonneg_right hmin hn
    _ = _ := by rw [affineJapaneseDecay_sq, affineJapaneseDecay_sq]; ring
theorem exactWeightedGreenKernel_sq_integrable
    (sigma : ℝ) (hsigma : 1 < sigma) :
    Integrable
      (fun p : ℝ × ℝ =>
        exactWeightedGreenKernel sigma p.1 p.2 ^ 2)
      (halfLineMeasure.prod halfLineMeasure) := by
  rw [halfLineMeasure, Measure.prod_restrict]
  have hmajor : IntegrableOn
      (fun p : ℝ × ℝ =>
        weightedSourceMajorant sigma p.1 * weightedSourceMajorant sigma p.2)
      (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)) (volume.prod volume) :=
    ((weightedSourceMajorant_integrable sigma hsigma).mul_prod
      (weightedSourceMajorant_integrable sigma hsigma)).integrableOn
  refine hmajor.mono'
    ((exactWeightedGreenKernel_uncurry_continuous sigma).pow 2
      |>.aestronglyMeasurable.restrict) ?_
  filter_upwards [ae_restrict_mem
    (measurableSet_Ioi.prod measurableSet_Ioi)] with p hp
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  exact exactWeightedGreenKernel_sq_le sigma hp.1 hp.2

theorem exactWeightedGreenKernel_memLp_two
    (sigma : ℝ) (hsigma : 1 < sigma) :
    MemLp (Function.uncurry (exactWeightedGreenKernel sigma)) 2
      (halfLineMeasure.prod halfLineMeasure) := by
  apply (memLp_two_iff_integrable_sq
    (exactWeightedGreenKernel_uncurry_continuous sigma).aestronglyMeasurable).2
  exact exactWeightedGreenKernel_sq_integrable sigma hsigma

def exactWeightedGreenKernelL2
    (sigma : ℝ) (hsigma : 1 < sigma) :
    RealKernelL2 halfLineMeasure :=
  (exactWeightedGreenKernel_memLp_two sigma hsigma).toLp
    (Function.uncurry (exactWeightedGreenKernel sigma))

def exactWeightedGreenOperator
    (sigma : ℝ) (hsigma : 1 < sigma) :
    RealL2 halfLineMeasure →L[ℝ] RealL2 halfLineMeasure :=
  operator (exactWeightedGreenKernelL2 sigma hsigma)

theorem exactWeightedGreenKernelL2_ae
    (sigma : ℝ) (hsigma : 1 < sigma) :
    (exactWeightedGreenKernelL2 sigma hsigma : ℝ × ℝ → ℝ) =ᵐ[
      halfLineMeasure.prod halfLineMeasure]
      Function.uncurry (exactWeightedGreenKernel sigma) :=
  (exactWeightedGreenKernel_memLp_two sigma hsigma).coeFn_toLp


theorem exactWeightedGreenOperator_kernel_certificate
    (sigma : ℝ) (hsigma : 1 < sigma) :
    IsHilbertSchmidtKernelOperator
      (exactWeightedGreenOperator sigma hsigma)
      (exactWeightedGreenKernelL2 sigma hsigma) :=
  operator_isHilbertSchmidtKernelOperator
    (exactWeightedGreenKernelL2 sigma hsigma)


theorem exactWeightedGreenOperator_compact (sigma : ℝ) (hsigma : 1 < sigma) :
    IsCompactOperator (exactWeightedGreenOperator sigma hsigma) := by
  unfold exactWeightedGreenOperator
  exact operator_isCompactOperator _

#print axioms exactWeightedGreenOperator_compact
#print axioms exactWeightedGreenOperator_kernel_certificate
end HBL.Modulation.Monopole
