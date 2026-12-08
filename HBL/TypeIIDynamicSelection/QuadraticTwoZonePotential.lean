import HBL.TypeIIDynamicSelection.QuadraticCoreTaylor
import HBL.TypeIIDynamicSelection.QuadraticCenteredGradient

/-! An inner inverse-linear density and outer inverse-quadratic/cubic tails
have explicit physical central moments. The same inequalities on the Euler
jet yield a uniform spatial derivative of the untruncated potential. -/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace HBL.TypeIIDynamicSelection.QuadraticTwoZonePotential
open HBL.Modulation.Monopole HBL.Modulation.AffineTail
open HBL.TypeIIDynamicSelection.QuadraticCentralPotential (centralMoment c)
open HBL.TypeIIDynamicSelection.QuadraticCenteredGradient
open HBL.TypeIIDynamicSelection.QuadraticCorePotential
open HBL.TypeIIDynamicSelection.QuadraticCoreTaylor

private abbrev μ : Measure ℝ := volume.restrict (Ioi 0)

private theorem tail_power (n : ℕ) (hn : 1<n) {R : ℝ} (hR : 0<R) :
    IntegrableOn (fun x : ℝ => 1/x^n) (Ioi R) ∧
    (∫ x in Ioi R, (1:ℝ)/x^n) = R^(-(n:ℝ)+1)/((n:ℝ)-1) := by
  have nh : -(n:ℝ) < -1 := by exact neg_lt_neg (by exact_mod_cast hn : (1:ℝ)<n)
  have e : (fun x : ℝ => 1/x^n) =ᵐ[volume.restrict (Ioi R)] fun x => x^(-(n:ℝ)) := by
    filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioi (a:=R))] with x hx
    rw [Real.rpow_neg (hR.trans hx).le,Real.rpow_natCast,one_div]
  refine ⟨(integrableOn_Ioi_rpow_of_lt nh hR).congr e.symm,?_⟩
  rw [integral_congr_ae e,integral_Ioi_rpow_of_lt nh hR]
  rw [show -(n:ℝ)+1 = -((n:ℝ)-1) by ring,div_neg_eq_neg_div,neg_div,neg_neg]

/-- The two estimates can come directly from differentiating the original density
on each side of the matching sphere. -/
theorem two_zone_moment {f : ℝ → ℝ} {D A B R r : ℝ} (hD : 0≤D) (hA : 0≤A) (hB : 0≤B)
    (hR : 0<R) (hr : 0<r) (mf : Measurable f)
    (near : ∀ y, 0<y → y<R → Bound y f (D*decay y))
    (far : ∀ y, R≤y → Bound y f (A/y^3+B/y^2)) :
    let M := D+A/R^3+B/R^2
    (∀ z, 0<z → rowIntegrable z f) ∧ IntegrableOn f (Ioi 0) ∧ |centralMoment f| ≤
      2*|c| *(D*Real.log (1+R)+A/(2*R^2)+B/R) ∧
    DifferentiableAt ℝ (radialHartreePotential f) r ∧
    |radialHartreePotential f r-centralMoment f| ≤ gradConstant*M*r ∧
    |deriv (radialHartreePotential f) r| ≤ gradConstant*M := by
  dsimp only
  obtain ⟨iw,ew⟩ := window_int hR.le
  obtain ⟨i3,e3⟩ := tail_power 3 (by decide) hR
  obtain ⟨i2,e2⟩ := tail_power 2 (by decide) hR
  let t := fun y : ℝ => A*(1/y^3)+B*(1/y^2)
  let u := (Ioi R).indicator t
  let v := fun y => D*window R y+u y
  have it : IntegrableOn t (Ioi R) := (i3.const_mul A).add (i2.const_mul B)
  have iu : Integrable u μ := ((integrable_indicator_iff measurableSet_Ioi).2 it).integrableOn
  have iv : Integrable v μ := (iw.const_mul D).add iu
  have dom : ∀ᵐ y ∂μ, ‖f y‖ ≤ v y := by
    filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioi (a:=(0:ℝ))),
      Measure.ae_ne μ R] with y hy hne
    by_cases h : y<R
    · simp only [v,u,indicator_of_notMem (show y∉Ioi R from not_lt.mpr h.le),
        add_zero,window,indicator_of_mem (show y∈Ioc (0:ℝ) R from ⟨hy,h.le⟩),Real.norm_eq_abs]
      exact (le_add_of_nonneg_right (abs_nonneg _)).trans (near y hy h).bound
    · have yy := lt_of_le_of_ne (le_of_not_gt h) (Ne.symm hne)
      simp only [v,u,window,indicator_of_notMem (show y∉Ioc (0:ℝ) R from fun z => not_le_of_gt yy z.2),
        mul_zero,zero_add,indicator_of_mem (show y∈Ioi R from yy),t,mul_one_div,Real.norm_eq_abs]
      exact (le_add_of_nonneg_right (abs_nonneg _)).trans (far y yy.le).bound
  have if' := iv.mono' mf.aestronglyMeasurable dom
  have sub : Ioi R ⊆ Ioi 0 := Ioi_subset_Ioi hR.le
  have val : (∫ y, v y ∂μ) = D*Real.log (1+R)+A/(2*R^2)+B/R := by
    simp only [v,u,integral_add (iw.const_mul D) iu,integral_const_mul,ew,integral_indicator measurableSet_Ioi,
      Measure.restrict_restrict measurableSet_Ioi,inter_eq_left.mpr sub,t,integral_add (i3.const_mul A) (i2.const_mul B),
      integral_const_mul,e3,e2]
    norm_num [Real.rpow_neg hR.le]
    ring
  have g := (norm_integral_le_integral_norm f (μ:=μ)).trans (integral_mono_ae if'.norm iv dom)
  rw [val,Real.norm_eq_abs] at g
  have jet (y : ℝ) (hy : 0<y) : Bound y f (D+A/R^3+B/R^2) := by
    by_cases h : y<R
    · apply (near y hy h).change
      have q : decay y ≤ 1 := by unfold decay; apply (div_le_one (by positivity)).2; linarith
      linarith [mul_le_mul_of_nonneg_left q hD,show 0≤A/R^3 by positivity,show 0≤B/R^2 by positivity]
    · have le := le_of_not_gt h
      apply (far y le).change
      have aa := div_le_div_of_nonneg_left hA (pow_pos hR 3) (pow_le_pow_left₀ hR.le le 3)
      have bb := div_le_div_of_nonneg_left hB (pow_pos hR 2) (pow_le_pow_left₀ hR.le le 2)
      linarith
  have rows (z : ℝ) (hz : 0<z) : rowIntegrable z f := row_of_bounded_integrable hz mf if'
    (fun y hy => (le_add_of_nonneg_right (abs_nonneg _)).trans (jet y hy).bound)
  refine ⟨rows,if',?_,true_centered_gradient hr mf if' (fun y hy => (jet y hy).smooth)
    (fun y hy => (jet y hy).bound)⟩
  rw [centralMoment,abs_mul,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
  exact mul_le_mul_of_nonneg_left g (by positivity)

#print axioms two_zone_moment
end HBL.TypeIIDynamicSelection.QuadraticTwoZonePotential
