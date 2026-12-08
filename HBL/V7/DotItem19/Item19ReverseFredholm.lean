import HBL.V7.DotItem19.Item19ReversePhysicalGreen

noncomputable section
open Filter Set MeasureTheory
open scoped Topology
namespace HBL.V7.Item19
open HBL.Modulation.AffineTail HBL.Modulation.Monopole HBL.L2Kernel

def dress (h : ℝ → ℝ) (r : ℝ) := (1+r^2)⁻¹*h r

theorem dress_memLp (σ : ℝ) (hσ : σ ≤ 2) (h : ℝ → ℝ)
    (hh : InWeightedL2 (-σ) h) : MemLp (dress h) 2 halfLineMeasure := by
  let P := fun r : ℝ => 1+r^2
  let B := fun r : ℝ => P r ^ (σ/2-1)
  have hp : Continuous P := by unfold P; fun_prop
  have hb : Continuous B := hp.rpow_const (fun x => Or.inl (by unfold P; positivity))
  have he : dress h = fun r => B r * (affineJapaneseWeight (-σ) r * h r) := by
    funext r
    unfold dress B affineJapaneseWeight
    change (P r)⁻¹ * h r = (P r) ^ (σ/2-1) * ((P r) ^ (-σ/2) * h r)
    rw [← mul_assoc,← Real.rpow_add (by unfold P; positivity)]
    rw [show σ/2-1 + -σ/2 = -1 by ring, Real.rpow_neg_one]
  rw [he]
  apply hh.of_le_mul (c := 1) (hb.aestronglyMeasurable.mul hh.aestronglyMeasurable)
  exact Eventually.of_forall fun r => by
    change ‖B r * (affineJapaneseWeight (-σ) r * h r)‖ ≤ 1 * ‖affineJapaneseWeight (-σ) r * h r‖
    rw [norm_mul,one_mul]
    apply mul_le_of_le_one_left (norm_nonneg _)
    have hp1 : 1 ≤ P r := by unfold P; nlinarith [sq_nonneg r]
    rw [Real.norm_of_nonneg (by unfold B; positivity)]
    unfold B
    nth_rw 2 [← Real.rpow_zero (P r)]
    exact Real.rpow_le_rpow_of_exponent_le hp1 (by linarith)

/-- From the actual physical Green representation recover the exact
Fredholm equation in the original weighted Hilbert model. -/
theorem physical_green_to_weighted_equation
    (σ : ℝ) (hσlo : 3/2 < σ) (hσhi : σ ≤ 2) (F : ℝ → ℝ)
    (hF : InWeightedL2 σ F) (V : RealL2 halfLineMeasure →L[ℝ] RealL2 halfLineMeasure)
    (x : RealL2 halfLineMeasure) (h : ℝ → ℝ)
    (hx : (x : ℝ → ℝ) =ᵐ[halfLineMeasure] dress h)
    (hg : EqOn h (physicalGreen (undress (V x)+F)) (Ici 0)) :
    x = weightedFreeGreenOperator (V x) +
      weightedSourceFredholmRightHandSide σ (by linarith) F hF := by
  let p := undress (V x)
  have hp := (physical_source_integrable_and_first_moment σ hσlo p
    (undress_weighted (V x) σ hσhi)).1
  have hf := (physical_source_integrable_and_first_moment σ hσlo F hF).1
  have hadd (r : ℝ) (hr : 0 ≤ r) :
      physicalGreen (p+F) r = physicalGreen p r + physicalGreen F r := by
    have row (u : ℝ → ℝ) (hu : Integrable u halfLineMeasure) :
        Integrable (fun t => min r t*u t) halfLineMeasure := by
      apply (hu.norm.const_mul r).mono'
        ((continuous_const.min continuous_id).aestronglyMeasurable.mul hu.aestronglyMeasurable)
      filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with t ht
      change 0 < t at ht
      change ‖min r t * u t‖ ≤ r * ‖u t‖
      rw [norm_mul,Real.norm_of_nonneg (le_min hr ht.le)]
      exact mul_le_mul_of_nonneg_right (min_le_left _ _) (norm_nonneg _)
    unfold physicalGreen
    simp only [Pi.add_apply,mul_add]
    exact integral_add (row p hp) (row F hf)
  apply Lp.ext
  filter_upwards [hx,actual_free_Green_representative (V x),
    actual_source_Green_representative σ (by linarith) F hF,
    Lp.coeFn_add (weightedFreeGreenOperator (V x))
      (weightedSourceFredholmRightHandSide σ (by linarith) F hF),
    ae_restrict_mem (μ := volume) measurableSet_Ioi] with r hr h1 h2 h3 hpos
  change 0 < r at hpos
  rw [hr,h3,Pi.add_apply,h1,h2,dress,hg hpos.le,hadd r hpos.le,mul_add]
  rfl

#print axioms dress_memLp
#print axioms physical_green_to_weighted_equation
end HBL.V7.Item19
