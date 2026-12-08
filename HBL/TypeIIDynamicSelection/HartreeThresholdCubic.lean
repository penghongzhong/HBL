import HBL.TypeIIDynamicSelection.RadialHartreePotentialEnergy
import HBL.TypeIIDynamicSelection.QuadraticPhysicalDensity
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-! Kelvin symmetry of the genuine nonlocal energy along the phase and
dilation kernel directions of the ground state. No assumption about the
stationarity or higher differentiability of the energy is used. -/
noncomputable section
open Set MeasureTheory Filter
namespace HBL.TypeIIDynamicSelection.HartreeThresholdCubic
open HBL.Modulation.AffineTail
open HBL.TypeIIDynamicSelection.RadialHartreePotentialEnergy
open HBL.TypeIIDynamicSelection.QuadraticPhysicalDensity

private abbrev W := bubble 1
def scaleRatio (r : ℝ) : ℝ := (1-r^2)/(2*(1+r^2))
def thresholdLine (a d t r : ℝ) : ℂ :=
  (W r : ℂ) * (⟨1+t*a*scaleRatio r,t*d⟩ : ℂ)

private theorem wformula (r : ℝ) : W r = (Real.sqrt (1+r^2))⁻¹ := by simp [W,bubble]
private theorem wpos (r : ℝ) : 0 < W r := by rw [wformula]; positivity
private theorem wfour (r : ℝ) : W r ^ 4 = ((1+r^2)^2)⁻¹ := by
  rw [wformula,inv_pow,show (Real.sqrt (1+r^2))^4 = ((Real.sqrt (1+r^2))^2)^2 by ring,
    Real.sq_sqrt (by positivity)]

theorem scale_tangent (r : ℝ) : W r * scaleRatio r = W r/2 + r*deriv W r := by
  let S := Real.sqrt (1+r^2)
  have hS : 0 < S := by dsimp [S]; positivity
  have hd : HasDerivAt (fun x : ℝ => Real.sqrt (1+x^2)) ((1/(2*S))*(2*r)) r := by
    convert (Real.hasDerivAt_sqrt (by positivity : 1+r^2 ≠ 0)).comp r
      (((hasDerivAt_id r).pow 2).const_add 1) using 1 <;> simp [Function.comp_def,S]
  have hw : deriv W r = -((1/(2*S))*(2*r))/S^2 := by
    have hp := (hd.inv hS.ne').deriv
    rw [show W = (fun x : ℝ => Real.sqrt (1+x^2))⁻¹ from funext wformula]
    exact hp
  rw [hw,wformula]
  unfold scaleRatio
  change S⁻¹ * _ = S⁻¹/2 + _
  have hid : S^2 = 1+r^2 := Real.sq_sqrt (by positivity)
  field_simp
  nlinarith

/-- This is the straight line through W with direction
a (W/2 + r W') + i d W. -/
theorem thresholdLine_eq (a d t r : ℝ) :
    thresholdLine a d t r = (W r : ℂ) + (t : ℂ) *
      ((a : ℂ)*(↑(W r/2 + r*deriv W r) : ℂ) + Complex.I*(d : ℂ)*(W r : ℂ)) := by
  rw [← scale_tangent]
  apply Complex.ext <;> simp [thresholdLine,Complex.mul_re,Complex.mul_im] <;> ring

private def den (a d t r : ℝ) : ℝ := ((1+t*a*scaleRatio r)^2+(t*d)^2)^2
private def rowIntegrand (a d t : ℝ) (z : ℝ × ℝ) : ℝ :=
  kernel z * W z.1^4 * W z.2^4 * (den a d t z.1 * den a d t z.2)

private theorem field_fourth (a d t r : ℝ) : ‖thresholdLine a d t r‖^4 = W r^4 * den a d t r := by
  unfold thresholdLine den
  rw [norm_mul,mul_pow,Complex.norm_real,Real.norm_of_nonneg (wpos _).le]
  congr 1
  rw [show ∀ z : ℂ, ‖z‖^4 = (‖z‖^2)^2 by intro z; ring,Complex.sq_norm,Complex.normSq_apply]
  simp only
  ring

private theorem potential_eq (a d t : ℝ) :
    potentialEnergy (thresholdLine a d t) = -(1/8:ℝ)*∫z, rowIntegrand a d t z ∂rayMeasure.prod rayMeasure := by
  unfold potentialEnergy rowIntegrand
  congr 1
  apply integral_congr_ae
  filter_upwards with z
  rw [field_fourth,field_fourth]
  ring

private theorem ratioBound (r : ℝ) : |scaleRatio r| ≤ 1 := by
  unfold scaleRatio
  rw [abs_div,abs_of_pos (by positivity : 0<2*(1+r^2)),div_le_one (by positivity),abs_le]
  constructor <;> nlinarith [sq_nonneg r]

private theorem integrable_row (a d t : ℝ) : Integrable (rowIntegrand a d t) (rayMeasure.prod rayMeasure) := by
  have hE : Integrable (envelope W) (rayMeasure.prod rayMeasure) := by
    apply envelope_integrable (B:=1) zero_le_one (by unfold W bubble; fun_prop)
    · intro r hr
      rw [wfour,←div_eq_mul_inv,div_le_one (by positivity)]
      nlinarith [sq_nonneg (r^2)]
    · apply integrable_inv_one_add_sq.integrableOn.mono' (by unfold W bubble; fun_prop)
      filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioi (a:=(0:ℝ)))] with r hr
      have hr' : 0 ≤ r := le_of_lt hr
      rw [Real.norm_of_nonneg (mul_nonneg hr' (by positivity)),wfour,←div_eq_mul_inv]
      apply (div_le_iff₀ (by positivity)).2
      field_simp
      nlinarith [sq_nonneg (r-1)]
  let B := (1+|t*a|)^2 + (t*d)^2
  have hB : 0 ≤ B := by unfold B; positivity
  have hdb (r : ℝ) : |den a d t r| ≤ B^2 := by
    unfold den
    rw [abs_of_nonneg (sq_nonneg _)]
    apply pow_le_pow_left₀ (by positivity)
    unfold B
    apply add_le_add_left
    rw [←sq_abs (1+t*a*scaleRatio r),←sq_abs (1+|t*a|),abs_of_nonneg (by positivity : 0≤1+|t*a|)]
    apply pow_le_pow_left₀ (abs_nonneg _)
    calc
      _ ≤ |(1:ℝ)|+|t*a*scaleRatio r| := abs_add_le _ _
      _ ≤ _ := by rw [abs_one,abs_mul]; gcongr; exact mul_le_of_le_one_right (abs_nonneg _) (ratioBound _)
  apply (hE.mul_const (B^2*B^2)).mono' (by apply Measurable.aestronglyMeasurable; unfold rowIntegrand den kernel hartreeRadialLog W bubble scaleRatio; fun_prop)
  filter_upwards with z
  unfold rowIntegrand envelope
  rw [Real.norm_eq_abs,abs_mul,abs_mul,abs_mul,abs_mul,abs_of_nonneg (pow_nonneg (wpos _).le _),
    abs_of_nonneg (pow_nonneg (wpos _).le _)]
  exact mul_le_mul_of_nonneg_left (mul_le_mul (hdb _) (hdb _) (abs_nonneg _) (sq_nonneg _)) (by positivity)

private theorem inv_subst (f : ℝ → ℝ) :
    (∫x, (x^2)⁻¹ * f x⁻¹ ∂rayMeasure) = ∫x, f x ∂rayMeasure := by
  have h := integral_comp_rpow_Ioi f (p:=-1) (by norm_num)
  convert h using 1
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioi (a:=(0:ℝ)))] with x hx
  rw [Real.rpow_neg_one]
  norm_num

private theorem kelvin (a d t x y : ℝ) (hx : 0 < x) (hy : 0 < y) :
    (x^2)⁻¹ * ((y^2)⁻¹ * rowIntegrand a d t (x⁻¹,y⁻¹)) = rowIntegrand a d (-t) (x,y) := by
  have hr (r : ℝ) (h : 0 < r) : scaleRatio r⁻¹ = -scaleRatio r := by unfold scaleRatio; field_simp; ring
  have hd (r : ℝ) (h : 0 < r) : den a d t r⁻¹ = den a d (-t) r := by unfold den; rw [hr _ h]; ring
  have hw (r : ℝ) (h : 0 < r) : W r⁻¹^4 = r^4*W r^4 := by rw [wfour,wfour]; field_simp; ring
  have hlog : hartreeRadialLog x⁻¹ y⁻¹ = hartreeRadialLog x y := by
    unfold hartreeRadialLog
    congr 1
    rw [show x⁻¹+y⁻¹ = (x+y)/(x*y) by field_simp; ring,
      show x⁻¹-y⁻¹=(y-x)/(x*y) by field_simp,abs_div,abs_of_pos (mul_pos hx hy),
      abs_sub_comm y x,div_div_div_cancel_right₀ (mul_ne_zero hx.ne' hy.ne')]
  unfold rowIntegrand kernel
  simp only
  rw [hd _ hx,hd _ hy,hw _ hx,hw _ hy,hlog]
  field_simp

theorem threshold_potential_even (a d : ℝ) : Function.Even (fun t => potentialEnergy (thresholdLine a d t)) := by
  intro t
  change potentialEnergy (thresholdLine a d (-t)) = potentialEnergy (thresholdLine a d t)
  rw [potential_eq,potential_eq,integral_prod _ (integrable_row _ _ _),integral_prod _ (integrable_row _ _ _)]
  congr 1
  rw [← inv_subst (fun x => ∫y, rowIntegrand a d t (x,y) ∂rayMeasure)]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioi (a:=(0:ℝ)))] with x hx
  rw [← inv_subst (fun y => rowIntegrand a d t (x⁻¹,y)),←integral_const_mul]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioi (a:=(0:ℝ)))] with y hy
  exact (kelvin a d t x y hx hy).symm

/-- The third variation of the physical Hartree potential along the full
two-dimensional static threshold plane vanishes. Kinetic energy is quadratic. -/
theorem threshold_cubic_vanishes (a d : ℝ) :
    iteratedDeriv 3 (fun t => potentialEnergy (thresholdLine a d t)) 0 = 0 := by
  let F := fun t => potentialEnergy (thresholdLine a d t)
  have h : (fun t => F (-t)) = F := funext (threshold_potential_even a d)
  have hh := iteratedDeriv_comp_neg 3 F 0
  rw [h] at hh
  norm_num at hh
  change iteratedDeriv 3 F 0 = 0
  linarith

/-- Coefficient at degree three of the original product of the fourth
power densities at the two integration radii, before integration. -/
def thresholdCubicDensity (a d : ℝ) (z : ℝ × ℝ) : ℝ :=
  let p := a*scaleRatio z.1
  let q := a*scaleRatio z.2
  kernel z * W z.1^4 * W z.2^4 *
    (4*p*(p^2+d^2) + 4*q*(q^2+d^2) + 4*p*(6*q^2+2*d^2) + 4*q*(6*p^2+2*d^2))

/-- Exact integral of the explicitly expanded cubic coefficient. This
assertion uses no totalized derivative operation. The odd samples of the
degree-eight integrand isolate its cubic coefficient. -/
theorem integrated_threshold_cubic (a d : ℝ) :
    Integrable (thresholdCubicDensity a d) (rayMeasure.prod rayMeasure) ∧
    (∫z, thresholdCubicDensity a d z ∂rayMeasure.prod rayMeasure) = 0 := by
  let μ := rayMeasure.prod rayMeasure
  let F := fun (k : ℝ) (z : ℝ × ℝ) => rowIntegrand a d k z - rowIntegrand a d (-k) z
  have hF (k : ℝ) : Integrable (F k) μ := (integrable_row a d k).sub (integrable_row a d (-k))
  have hzero (k : ℝ) : (∫z, F k z ∂μ) = 0 := by
    have hh := threshold_potential_even a d k
    change potentialEnergy (thresholdLine a d (-k)) = potentialEnergy (thresholdLine a d k) at hh
    rw [potential_eq,potential_eq] at hh
    unfold F μ
    rw [integral_sub (integrable_row ..) (integrable_row ..)]
    linarith
  have hfun : thresholdCubicDensity a d = fun z =>
      (-61/180)*F 1 z + (169/720)*F 2 z + (-1/20)*F 3 z + (7/1440)*F 4 z := by
    funext z
    unfold thresholdCubicDensity F rowIntegrand den
    ring
  rw [hfun]
  have h1 := (hF 1).const_mul (-61/180)
  have h2 := (hF 2).const_mul (169/720)
  have h3 := (hF 3).const_mul (-1/20)
  have h4 := (hF 4).const_mul (7/1440)
  refine ⟨((h1.add h2).add h3).add h4,?_⟩
  have hi := integral_add ((h1.add h2).add h3) h4
  have hj := integral_add (h1.add h2) h3
  have hk := integral_add h1 h2
  simp only [Pi.add_apply] at hi hj hk
  change (∫z, _ ∂μ) = 0
  rw [hi,hj,hk]
  simp only [integral_const_mul,hzero,mul_zero,add_zero]

#print axioms integrated_threshold_cubic

#print axioms scale_tangent
#print axioms threshold_potential_even
#print axioms threshold_cubic_vanishes
end HBL.TypeIIDynamicSelection.HartreeThresholdCubic
