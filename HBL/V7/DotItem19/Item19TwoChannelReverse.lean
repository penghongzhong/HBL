import HBL.V7.DotItem19.Item19ReverseFredholm

noncomputable section
open Filter Set MeasureTheory
open scoped Topology
namespace HBL.V7.Item19
open HBL.Modulation.AffineTail HBL.Modulation.Monopole HBL.L2Kernel

structure ZeroSlopeDirichlet (h : ℝ → ℝ) : Prop where
  diff : DifferentiableOn ℝ h (Ioi 0)
  cont0 : ContinuousWithinAt h (Ioi 0) 0
  val0 : h 0 = 0
  derivAC : ∀ a b : ℝ, 0 < a → a ≤ b → AbsolutelyContinuousOnInterval (deriv h) a b
  slope : Tendsto (deriv h) atTop (𝓝 0)

theorem reverse_via_physical_potential
    (σ : ℝ) (hσlo : 3/2 < σ) (hσhi : σ ≤ 2)
    (F h : ℝ → ℝ) (hF : InWeightedL2 σ F)
    (V : RealL2 halfLineMeasure →L[ℝ] RealL2 halfLineMeasure)
    (x : RealL2 halfLineMeasure) (hb : ZeroSlopeDirichlet h)
    (hx : (x : ℝ → ℝ) =ᵐ[halfLineMeasure] dress h)
    (hode : ∀ᵐ r ∂halfLineMeasure, -deriv (deriv h) r = undress (V x) r + F r) :
    x = weightedFreeGreenOperator (V x) +
      weightedSourceFredholmRightHandSide σ (by linarith) F hF := by
  let g := undress (V x) + F
  have hg : InWeightedL2 σ g := by
    unfold InWeightedL2
    convert (undress_weighted (V x) σ hσhi).add hF using 1
    funext r
    simp [g,mul_add]
  have hi := (physical_source_integrable_and_first_moment σ hσlo g hg).1
  have he : ∀ᵐ r ∂halfLineMeasure, deriv (deriv h) r = -g r := by
    filter_upwards [hode] with r hr
    change _ = -(undress (V x) r+F r)
    linarith
  exact physical_green_to_weighted_equation σ hσlo hσhi F hF V x h hx
    (reverse_physicalGreen h g hi hb.diff hb.cont0 hb.val0 hb.derivAC he hb.slope)

theorem plus_reverse_original_equation
    (σ : ℝ) (hσlo : 3/2 < σ) (hσhi : σ ≤ 2)
    (F h : ℝ → ℝ) (hF : InWeightedL2 σ F) (hh : InWeightedL2 (-σ) h)
    (hb : ZeroSlopeDirichlet h) (hode : hPlusApply h =ᵐ[halfLineMeasure] F) :
    let x := (dress_memLp σ hσhi h hh).toLp (dress h)
    (1-weightedBirmanSchwingerOperator) x =
      weightedSourceFredholmRightHandSide σ (by linarith) F hF := by
  let x := (dress_memLp σ hσhi h hh).toLp (dress h)
  have hx : (x : ℝ → ℝ) =ᵐ[halfLineMeasure] dress h :=
    (dress_memLp σ hσhi h hh).coeFn_toLp
  have he := reverse_via_physical_potential σ hσlo hσhi F h hF
    weightedPotentialOperator x hb hx ?_
  · change x - weightedFreeGreenOperator (weightedPotentialOperator x) = _
    exact sub_eq_iff_eq_add.mpr (he.trans (add_comm _ _))
  · filter_upwards [hode,actual_plus_undress x h hx] with r hr hp
    rw [hPlusApply,potential] at hr
    rw [hp,physicalHartree_eq_nonlocalApply]
    linear_combination hr

theorem minus_reverse_original_equation
    (σ : ℝ) (hσlo : 3/2 < σ) (hσhi : σ ≤ 2)
    (F h : ℝ → ℝ) (hF : InWeightedL2 σ F) (hh : InWeightedL2 (-σ) h)
    (hb : ZeroSlopeDirichlet h) (hode : hMinusApply h =ᵐ[halfLineMeasure] F) :
    let x := (dress_memLp σ hσhi h hh).toLp (dress h)
    (1-weightedPhaseBirman) x =
      weightedSourceFredholmRightHandSide σ (by linarith) F hF := by
  let x := (dress_memLp σ hσhi h hh).toLp (dress h)
  let V := (3 : ℝ) • ContinuousLinearMap.id ℝ (RealL2 halfLineMeasure)
  have hx : (x : ℝ → ℝ) =ᵐ[halfLineMeasure] dress h :=
    (dress_memLp σ hσhi h hh).coeFn_toLp
  have he := reverse_via_physical_potential σ hσlo hσhi F h hF V x hb hx ?_
  · change x - (3:ℝ) • weightedFreeGreenOperator x = _
    change x = weightedFreeGreenOperator ((3:ℝ) • x) + _ at he
    rw [map_smul] at he
    exact sub_eq_iff_eq_add.mpr (he.trans (add_comm _ _))
  · filter_upwards [hode,actual_minus_undress x h hx] with r hr hp
    rw [hMinusApply] at hr
    change -deriv (deriv h) r = undress ((3:ℝ) • x) r + F r
    rw [hp]
    linarith

#print axioms plus_reverse_original_equation
#print axioms minus_reverse_original_equation
end HBL.V7.Item19
