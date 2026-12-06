import HBL.AffineTailLemmaClosed
import HBL.WeightedHartreePointwiseBound
import Mathlib.Tactic

/-! Actual weighted source bridge for environment 19.
The exact historical Hartree row-square identity gives W^3 decay;
this is converted to the manuscript Japanese-bracket norm, without
assuming the weighted nonlocal mapping as an input. -/
noncomputable section
open Set MeasureTheory Filter
namespace HBL.V7.Env19Weighted
open HBL.Modulation HBL.Modulation.AffineTail HBL.Modulation.Monopole
open HBL.L2Kernel

theorem weight_continuous (sigma : ℝ) : Continuous (affineJapaneseWeight sigma) := by
  unfold affineJapaneseWeight
  have h : Continuous (fun r : ℝ => 1 + r ^ 2) := by fun_prop
  exact h.rpow_const (fun r => Or.inl (by positivity))

theorem weight_bubble_cube (sigma r : ℝ) :
    affineJapaneseWeight sigma r * bubble r ^ 3 =
      affineJapaneseDecay (3 - sigma) r := by
  unfold affineJapaneseWeight affineJapaneseDecay bubble
  have hbase : 0 < 1 + r ^ 2 := by positivity
  rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hbase.le, ← Real.rpow_natCast,
    ← Real.rpow_mul hbase.le, ← Real.rpow_add hbase]
  congr 1
  ring

theorem bubble_cube_weighted_memLp (sigma : ℝ) (hs : sigma < 5 / 2) :
    InWeightedL2 sigma (fun r => bubble r ^ 3) := by
  unfold InWeightedL2
  have he : (fun r => affineJapaneseWeight sigma r * bubble r ^ 3) =
      affineJapaneseDecay (3 - sigma) :=
    funext (weight_bubble_cube sigma)
  rw [he]
  exact affineJapaneseDecay_memLp_two (3 - sigma) (by linarith)

theorem weighted_nonlocal_memLp
    (q : ℝ → ℝ) (hq : MemLp (fun r => weightedGreenDecay r * q r) 2 halfLineMeasure)
    (sigma : ℝ) (hs : sigma < 5 / 2) :
    InWeightedL2 sigma (nonlocalApply q) := by
  let x : RealL2 halfLineMeasure := hq.toLp (fun rho => weightedGreenDecay rho * q rho)
  let C : ℝ := Real.sqrt (288 * Real.pi) * ‖x‖
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hx := weightedHartreeOperator_ae_pointwise x
  have he : nonlocalApply q =ᵐ[halfLineMeasure]
      (fun r => weightedGreenDecay r * weightedHartreeOperator x r) := by
    filter_upwards [hx] with r hr
    have hc := weightedHartreePointwise_conjugation q hq r
    change weightedHartreePointwise x r = (1 + r ^ 2) * nonlocalApply q r at hc
    rw [hr, hc]
    unfold weightedGreenDecay
    field_simp
  have hm : AEStronglyMeasurable (nonlocalApply q) halfLineMeasure :=
    (weightedGreenDecay_continuous.aestronglyMeasurable.mul
      (Lp.memLp (weightedHartreeOperator x)).aestronglyMeasurable).congr he.symm
  have hmajor := (bubble_cube_weighted_memLp sigma hs).const_mul C
  unfold InWeightedL2
  refine hmajor.mono' ((weight_continuous sigma).aestronglyMeasurable.mul hm) ?_
  filter_upwards [nonlocalApply_ae_norm_le_of_weighted_memLp q hq] with r hr
  change |nonlocalApply q r| ≤
    Real.sqrt (288 * Real.pi) * bubble r ^ 3 * ‖x‖ at hr
  have hw : 0 ≤ affineJapaneseWeight sigma r := by unfold affineJapaneseWeight; positivity
  have hb : 0 ≤ bubble r ^ 3 := by unfold bubble; positivity
  change ‖affineJapaneseWeight sigma r * nonlocalApply q r‖ ≤
    ‖C * (affineJapaneseWeight sigma r * bubble r ^ 3)‖
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hw, Real.norm_eq_abs,
    abs_of_nonneg (mul_nonneg hC (mul_nonneg hw hb))]
  calc
    affineJapaneseWeight sigma r * |nonlocalApply q r| ≤
      affineJapaneseWeight sigma r *
        (Real.sqrt (288 * Real.pi) * bubble r ^ 3 * ‖x‖) :=
          mul_le_mul_of_nonneg_left hr hw
    _ = C * (affineJapaneseWeight sigma r * bubble r ^ 3) := by dsimp [C]; ring

theorem weighted_source_integrable
    (g : ℝ → ℝ) (sigma : ℝ) (hs : 1 / 2 < sigma)
    (hg : InWeightedL2 sigma g) :
    IntegrableOn g (Ioi (0 : ℝ)) := by
  have h := (affineJapaneseDecay_memLp_two sigma hs).integrable_mul hg
  refine h.congr ?_
  filter_upwards with r
  change affineJapaneseDecay sigma r * (affineJapaneseWeight sigma r * g r) = g r
  rw [← mul_assoc, affineJapaneseDecay_mul_weight, one_mul]

theorem radius_weighted_decay_memLp
    (sigma : ℝ) (hs : 3 / 2 < sigma) :
    MemLp (fun r => r * affineJapaneseDecay sigma r) 2 halfLineMeasure := by
  have hd := affineJapaneseDecay_memLp_two (sigma - 1) (by linarith)
  refine hd.mono' ((continuous_id.mul (affineJapaneseDecay_continuous sigma)).aestronglyMeasurable) ?_
  filter_upwards with r
  have hb : 0 < 1 + r ^ 2 := by positivity
  have hd0 : 0 ≤ affineJapaneseDecay sigma r := by unfold affineJapaneseDecay; positivity
  have hd1 : 0 ≤ affineJapaneseDecay (sigma - 1) r := by unfold affineJapaneseDecay; positivity
  have habs : |r| ≤ Real.sqrt (1 + r ^ 2) := by
    rw [Real.le_sqrt (abs_nonneg _) hb.le, sq_abs]
    linarith
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hd0, Real.norm_eq_abs, abs_of_nonneg hd1]
  calc
    |r| * affineJapaneseDecay sigma r ≤
      Real.sqrt (1 + r ^ 2) * affineJapaneseDecay sigma r :=
        mul_le_mul_of_nonneg_right habs hd0
    _ = affineJapaneseDecay (sigma - 1) r := by
      unfold affineJapaneseDecay
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add hb]
      congr 1
      ring

theorem weighted_source_first_moment
    (g : ℝ → ℝ) (sigma : ℝ) (hs : 3 / 2 < sigma)
    (hg : InWeightedL2 sigma g) :
    IntegrableOn (fun r => r * g r) (Ioi (0 : ℝ)) := by
  have h := (radius_weighted_decay_memLp sigma hs).integrable_mul hg
  refine h.congr ?_
  filter_upwards with r
  change (r * affineJapaneseDecay sigma r) * (affineJapaneseWeight sigma r * g r) = r * g r
  rw [show (r * affineJapaneseDecay sigma r) * (affineJapaneseWeight sigma r * g r) =
      r * (affineJapaneseDecay sigma r * affineJapaneseWeight sigma r) * g r by ring,
    affineJapaneseDecay_mul_weight, mul_one]

#print axioms weight_continuous
#print axioms weight_bubble_cube
#print axioms bubble_cube_weighted_memLp
#print axioms weighted_nonlocal_memLp
#print axioms weighted_source_integrable
#print axioms radius_weighted_decay_memLp
#print axioms weighted_source_first_moment
end HBL.V7.Env19Weighted
