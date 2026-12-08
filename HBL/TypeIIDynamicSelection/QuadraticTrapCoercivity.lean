import HBL.TypeIIDynamicSelection.QuadraticLocalHessian
import HBL.TypeIIDynamicSelection.HartreeThresholdCubic
import HBL.TypeIIDynamicSelection.QuadraticEnergyForcing
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! The physical trap controls the two threshold coefficients even though
neither threshold mode has finite mass. All moments below are computed
from the same complex radial field. -/
noncomputable section
open Set MeasureTheory Filter
open scoped ENNReal Topology
namespace HBL.TypeIIDynamicSelection.QuadraticTrapCoercivity
open HBL.TypeIIDynamicSelection.HartreeThresholdCubic HBL.TypeIIDynamicSelection.QuadraticPhysicalDensity
open HBL.TypeIIDynamicSelection.QuadraticTypeII HBL.TypeIIDynamicSelection.TerminalMassRigidity
open HBL.TypeIIDynamicSelection.QuadraticPhysicalPotential HBL.TypeIIDynamicSelection.QuadraticWeakLimit
open HBL.TypeIIDynamicSelection.QuadraticQuarticDerivative HBL.TypeIIDynamicSelection.QuadraticPhysicalForcing
open HBL.TypeIIDynamicSelection.QuadraticRadialHardy

private abbrev μ : Measure ℝ := volume.restrict (Ioi 0)
private abbrev W := bubble 1
def threshold (a d r : ℝ) : ℂ := ⟨a * scaleRatio r * W r, d * W r⟩
def fullField (a d : ℝ) (v : RayL2) (r : ℝ) := threshold a d r + rayField v r
def trapDensity (g : ℝ → ℂ) (r : ℝ) := r^4*‖g r‖^2
def reducedEnergy (M : ℝ) (v : RayL2) (g : ℝ → ℂ) :=
  ‖v‖^2 + (∫ r, trapDensity g r ∂μ)/(18*M^4)

private theorem w2 (r : ℝ) : W r^2 = 1/(1+r^2) := by
  simp [bubble,inv_pow,Real.sq_sqrt (by positivity : 0 ≤ 1+r^2)]
private theorem thresh_sq (a d r : ℝ) : ‖threshold a d r‖^2 =
    ((a*scaleRatio r)^2+d^2)/(1+r^2) := by
  rw [Complex.sq_norm,Complex.normSq_apply]
  dsimp [threshold]
  linear_combination ((a*scaleRatio r)^2+d^2) * w2 r

private theorem ratio_le (r : ℝ) : |scaleRatio r| ≤ 1 := by
  unfold scaleRatio
  apply abs_le.mpr
  constructor
  · apply (le_div_iff₀ (by positivity)).2; nlinarith [sq_nonneg r]
  · apply (div_le_iff₀ (by positivity)).2; nlinarith [sq_nonneg r]

private theorem outer_ratio {r : ℝ} (hr : 2 ≤ r) : scaleRatio r ≤ -(1/4) := by
  unfold scaleRatio
  apply (div_le_iff₀ (by positivity)).2
  nlinarith [mul_nonneg (sub_nonneg.mpr hr) (show 0 ≤ r+2 by linarith)]

private theorem shell_lower (a d : ℝ) {r : ℝ} (hr : 2 ≤ r) :
    a^2+d^2 ≤ 32*r^2*‖threshold a d r‖^2 := by
  have h := outer_ratio hr
  have h₂ : 1/16 ≤ (scaleRatio r)^2 := by nlinarith [sq_nonneg (scaleRatio r+1/4)]
  have hh : a^2+d^2 ≤ 16*((a*scaleRatio r)^2+d^2) := by
    nlinarith [mul_le_mul_of_nonneg_left h₂ (sq_nonneg a),sq_nonneg d]
  rw [thresh_sq,← mul_div_assoc]
  apply (le_div_iff₀ (by positivity)).2
  have hx : 1+r^2 ≤ 2*r^2 := by nlinarith [sq_nonneg (r-1)]
  nlinarith only [mul_le_mul_of_nonneg_right hh (by positivity : 0 ≤ 1+r^2),
    mul_le_mul_of_nonneg_right hx (show 0 ≤ 16*((a*scaleRatio r)^2+d^2) by positivity)]

private theorem inner_upper (a d r : ℝ) : r^2*‖threshold a d r‖^2 ≤ a^2+d^2 := by
  have hr := pow_le_pow_left₀ (abs_nonneg _) (ratio_le r) 2
  rw [sq_abs,one_pow] at hr
  rw [thresh_sq,← mul_div_assoc]
  apply (div_le_iff₀ (by positivity)).2
  have h : (a*scaleRatio r)^2+d^2 ≤ a^2+d^2 := by nlinarith [mul_le_mul_of_nonneg_left hr (sq_nonneg a)]
  nlinarith [mul_le_mul_of_nonneg_left h (sq_nonneg r),sq_nonneg a,sq_nonneg d]

private theorem plus_sq (a b : ℂ) : ‖a+b‖^2 ≤ 2*(‖a‖^2+‖b‖^2) := by
  have h := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le a b) 2
  nlinarith [sq_nonneg (‖a‖-‖b‖)]

theorem measurable_fullField (a d : ℝ) (v : RayL2) : Measurable (fullField a d v) := by
  have hv : Measurable (rayField v) := (continuous_primitive v).measurable.div Complex.continuous_ofReal.measurable
  apply Measurable.add _ hv
  unfold threshold scaleRatio W bubble
  simp only [Complex.mk_eq_add_mul_I]
  fun_prop

private theorem mom_nn (g : ℝ → ℂ) (r : ℝ) : 0 ≤ trapDensity g r := by unfold trapDensity; positivity

private theorem shell_coeffs_raw (a d : ℝ) (v : RayL2) {M : ℝ} (hM : 2 ≤ M)
    (hI : Integrable (trapDensity (fullField a d v)) μ) :
    M^3*(a^2+d^2) ≤ 64*(∫ r, trapDensity (fullField a d v) r ∂μ)+512*M^4*‖v‖^2 := by
  let S := Ioc M (2*M)
  let g := fullField a d v
  have h0 : 0 < M := by linarith
  have hset : S ⊆ Ioi 0 := fun r hr => h0.trans hr.1
  have im : IntegrableOn (trapDensity g) S := (show IntegrableOn (trapDensity g) (Ioi 0) volume from hI).mono_set hset
  have ic (c : ℝ) : IntegrableOn (fun _ : ℝ => c) S := integrableOn_const (by dsimp [S]; simp)
  have measureC (c : ℝ) : (∫ _ in S, c) = M*c := by
    simp [S,show 2*M-M=M by ring, max_eq_left h0.le,smul_eq_mul]
  have h := integral_mono_ae (ic (M^2*(a^2+d^2))) ((im.const_mul 64).add (ic (512*M^3*‖v‖^2))) (by
    filter_upwards [ae_restrict_mem (μ:=volume) (s:=S) measurableSet_Ioc] with r hr
    have hr0 : 0 < r := hset hr
    have hl := shell_lower a d (hM.trans hr.1.le)
    have ht : ‖threshold a d r‖^2 ≤ 2*(‖g r‖^2+‖rayField v r‖^2) := by
      simpa [g,fullField] using plus_sq (g r) (-(rayField v r))
    have hq := field_sq_bound (q:=v) le_rfl hr0
    have hm := pow_le_pow_left₀ h0.le hr.1.le 2
    have hm' := pow_le_pow_left₀ (show 0 ≤ r from hr0.le) hr.2 3
    dsimp only [Pi.add_apply,trapDensity]
    nlinarith only [mul_le_mul_of_nonneg_right hm (show 0 ≤ a^2+d^2 by positivity),
      mul_le_mul_of_nonneg_left hl (sq_nonneg r),
      mul_le_mul_of_nonneg_left ht (show 0 ≤ 32*r^4 by positivity),
      mul_le_mul_of_nonneg_left hq (show 0 ≤ 64*r^3 by positivity),
      mul_le_mul_of_nonneg_right hm' (show 0 ≤ 64*‖v‖^2 by positivity)])
  simp only [Pi.add_apply] at h
  rw [measureC,integral_add (im.const_mul 64) (ic (512*M^3*‖v‖^2)),integral_const_mul,measureC] at h
  have hinc := setIntegral_mono_set hI (Eventually.of_forall fun r => mom_nn g r) hset.eventuallySubset
  change _ ≤ 64*(∫ r, trapDensity g r ∂μ)+_
  nlinarith

/-- Squared phase/dilation coefficients are bounded by the square-root
time radius times the reduced energy, with no pointwise bound on g. -/
theorem trapped_threshold_coefficients (a d : ℝ) (v : RayL2) {M : ℝ} (hM : 2 ≤ M)
    (hI : Integrable (trapDensity (fullField a d v)) μ) :
    a^2+d^2 ≤ 1152*M*reducedEnergy M v (fullField a d v) := by
  have h0 : 0 < M := by linarith
  have h := shell_coeffs_raw a d v hM hI
  unfold reducedEnergy
  field_simp
  nlinarith only [h,show 0 ≤ M^4*‖v‖^2 by positivity]

/-- Uniform finite mass of the full perturbation after the two non-L²
threshold modes are included, with precisely one square-root-time loss. -/
theorem trapped_physical_mass (a d : ℝ) (v : RayL2) {M : ℝ} (hM : 2 ≤ M)
    (hI : Integrable (trapDensity (fullField a d v)) μ) :
    let g := fullField a d v
    IntegrableOn (fun r => r^2*‖g r‖^2) (Ioi 0) ∧
      (∫ r in Ioi (0:ℝ), r^2*‖g r‖^2) ≤ 2324*M^2*reducedEnergy M v g := by
  let g := fullField a d v
  let f := fun r : ℝ => r^2*‖g r‖^2
  let A := a^2+d^2
  let B := 2*A+2*M*‖v‖^2
  let J := ∫ r, trapDensity g r ∂μ
  let D := reducedEnergy M v g
  have h0 : 0 < M := by linarith
  have hj : 0 ≤ J := integral_nonneg fun r => mom_nn g r
  have hm : Measurable f := by dsimp [f,g]; exact (measurable_id.pow_const 2).mul ((measurable_fullField a d v).norm.pow_const 2)
  have fnn (r : ℝ) : 0 ≤ f r := by dsimp [f]; positivity
  have ic : IntegrableOn (fun _ : ℝ => B) (Ioc 0 M) := integrableOn_const (by simp)
  have hn : ∀ᵐ r ∂volume.restrict (Ioc (0:ℝ) M), f r ≤ B := by
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioc] with r hr
    have hq := field_sq_bound (q:=v) le_rfl hr.1
    have hf := plus_sq (threshold a d r) (rayField v r)
    dsimp [B,A,f,g,fullField]
    nlinarith only [mul_le_mul_of_nonneg_left hf (sq_nonneg r),inner_upper a d r,
      mul_le_mul_of_nonneg_left hq hr.1.le,mul_le_mul_of_nonneg_right hr.2 (sq_nonneg ‖v‖)]
  have inear : IntegrableOn f (Ioc 0 M) :=
    ic.mono' hm.aestronglyMeasurable (hn.mono fun r h => (Real.norm_of_nonneg (fnn r)).symm ▸ h)
  have bn : (∫ r in Ioc 0 M, f r) ≤ M*B := by
    simpa [smul_eq_mul,max_eq_left h0.le] using integral_mono_ae inear ic hn
  have ss : Ioi M ⊆ Ioi 0 := fun _ h => h0.trans h
  have iJ := (show IntegrableOn (trapDensity g) (Ioi 0) volume from hI).mono_set ss
  have hf : ∀ᵐ r ∂volume.restrict (Ioi M), f r ≤ (M^2)⁻¹*trapDensity g r := by
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with r hr
    rw [← div_eq_inv_mul]
    apply (le_div_iff₀ (by positivity)).2
    have h := pow_le_pow_left₀ h0.le (show M ≤ r from hr.le) 2
    dsimp [f,trapDensity]
    nlinarith only [mul_le_mul_of_nonneg_right h (show 0 ≤ r^2*‖g r‖^2 by positivity)]
  have ifar : IntegrableOn f (Ioi M) := (iJ.const_mul _).mono' hm.aestronglyMeasurable
    (hf.mono fun r h => (Real.norm_of_nonneg (fnn r)).symm ▸ h)
  have bf : (∫ r in Ioi M, f r) ≤ (M^2)⁻¹*J := by
    apply (integral_mono_ae ifar (iJ.const_mul _) hf).trans
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left (setIntegral_mono_set hI (Eventually.of_forall (mom_nn g)) ss.eventuallySubset) (by positivity)
  have hU : Ioc (0:ℝ) M ∪ Ioi M = Ioi 0 := Ioc_union_Ioi_eq_Ioi h0.le
  have dis : Disjoint (Ioc (0:ℝ) M) (Ioi M) := Set.disjoint_left.mpr (fun _ h k => (not_lt_of_ge h.2) k)
  change IntegrableOn f (Ioi 0) ∧ _
  refine ⟨hU ▸ inear.union ifar,?_⟩
  change (∫ r in Ioi (0:ℝ), f r) ≤ 2324*M^2*D
  rw [← hU,setIntegral_union dis measurableSet_Ioi inear ifar]
  have eV : ‖v‖^2 ≤ D := by dsimp [D,reducedEnergy]; linarith [div_nonneg hj (by positivity : 0 ≤ 18*M^4)]
  have eJ : (M^2)⁻¹*J ≤ 18*M^2*D := by
    dsimp only [D,reducedEnergy,J]
    field_simp
    nlinarith only [show 0 ≤ M^4*‖v‖^2 by positivity]
  have eA : A ≤ 1152*M*D := trapped_threshold_coefficients a d v hM hI
  dsimp only [B] at bn
  nlinarith only [bn,bf,eJ,mul_le_mul_of_nonneg_left eA h0.le,mul_le_mul_of_nonneg_left eV (sq_nonneg M)]

private theorem wpos (r : ℝ) : 0 < W r := by simp [W,bubble]; positivity
private theorem wdiff (r : ℝ) : DifferentiableAt ℝ W r := by
  unfold W bubble
  fun_prop (disch := positivity)

private theorem ratio_jet (r : ℝ) : HasDerivAt scaleRatio (-2*r/(1+r^2)^2) r := by
  have h := ((hasDerivAt_const r (1:ℝ)).sub ((hasDerivAt_id r).pow 2)).div
    ((((hasDerivAt_id r).pow 2).const_add 1).const_mul 2) (by dsimp; positivity)
  apply h.congr_deriv
  dsimp
  field_simp
  ring

private theorem thresh_deriv (a d r : ℝ) :
    (r*‖deriv (threshold a d) r‖)^2 ≤ 32*(a^2+d^2)*(1+r^2)⁻¹ := by
  let S := scaleRatio r
  let S' := -2*r/(1+r^2)^2
  let W' := deriv W r
  let x := a*(S'*W r+S*W')
  let y := d*W'
  have hre := ((ratio_jet r).mul (wdiff r).hasDerivAt).const_mul a
  have him := (wdiff r).hasDerivAt.const_mul d
  have ht : HasDerivAt (threshold a d) (⟨x,y⟩ : ℂ) r := by
    have h := hre.ofReal_comp.add (him.ofReal_comp.mul_const Complex.I)
    convert h using 1
    · ext z
      rw [threshold,Complex.mk_eq_add_mul_I]
      dsimp
      push_cast
      ring
    · rw [Complex.mk_eq_add_mul_I]
  have star : r*W' = W r*(S-1/2) := by
    have h := scale_tangent r
    dsimp only [W',S]
    linarith
  have ho : -1 ≤ S ∧ S ≤ 1 := abs_le.mp (ratio_le r)
  have hs' : |r*S'| ≤ 2 := by
    dsimp [S']
    rw [← mul_div_assoc,abs_div,abs_of_nonpos (by nlinarith [sq_nonneg r] : r*(-2*r) ≤ 0),
      abs_of_pos (by positivity : 0 < (1+r^2)^2)]
    apply (div_le_iff₀ (by positivity)).2
    nlinarith [sq_nonneg r,sq_nonneg (r^2)]
  have hw : |r*W'| ≤ 2*W r := by
    rw [star,abs_mul,abs_of_pos (wpos r)]
    nlinarith only [mul_le_mul_of_nonneg_left (show |S-1/2| ≤ 2 from abs_le.mpr ⟨by linarith [ho.1],by linarith [ho.2]⟩) (wpos r).le]
  have hsum : |r*(S'*W r+S*W')| ≤ 4*W r := by
    rw [show r*(S'*W r+S*W') = (r*S')*W r+S*(r*W') by ring]
    apply (abs_add_le _ _).trans
    rw [abs_mul (r*S'),abs_mul S,abs_of_pos (wpos r)]
    nlinarith only [mul_le_mul_of_nonneg_right hs' (wpos r).le,
      mul_le_mul_of_nonneg_right (ratio_le r) (abs_nonneg (r*W')),hw]
  have hx : |r*x| ≤ |a| *(4*W r) := by
    rw [show r*x=a*(r*(S'*W r+S*W')) by dsimp [x]; ring,abs_mul]
    exact mul_le_mul_of_nonneg_left hsum (abs_nonneg _)
  have hy : |r*y| ≤ |d| *(2*W r) := by
    rw [show r*y=d*(r*W') by dsimp [y]; ring,abs_mul]
    exact mul_le_mul_of_nonneg_left hw (abs_nonneg _)
  have xx := pow_le_pow_left₀ (abs_nonneg _) hx 2
  have yy := pow_le_pow_left₀ (abs_nonneg _) hy 2
  simp only [mul_pow,sq_abs] at xx yy
  rw [ht.deriv,mul_pow,Complex.sq_norm,Complex.normSq_apply,← one_div,← w2]
  dsimp only
  nlinarith only [xx,yy,mul_nonneg (sq_nonneg a) (sq_nonneg (W r)),mul_nonneg (sq_nonneg d) (sq_nonneg (W r))]

private theorem field_grad (v : RayL2) :
    IntegrableOn (fun r => (r*‖fieldGradient v r‖)^2) (Ioi 0) ∧
      (∫ r in Ioi (0:ℝ), (r*‖fieldGradient v r‖)^2) ≤ 10*‖v‖^2 := by
  have hf : Measurable (rayField v) := (continuous_primitive v).measurable.div Complex.continuous_ofReal.measurable
  have hg : Measurable (fieldGradient v) := ((Lp.stronglyMeasurable v).measurable.sub hf).div Complex.continuous_ofReal.measurable
  apply real_L2 (measurable_id.mul hg.norm) (by positivity)
  convert physical_gradient_energy v using 1
  · apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioi (a:=(0:ℝ)))] with r hr
    change 0 < r at hr
    change ‖r*‖fieldGradient v r‖‖ₑ^2 = ENNReal.ofReal (r^2) * ‖fieldGradient v r‖ₑ^2
    simp only [enorm_mul,enorm_norm,mul_pow,ENNReal.ofReal_pow hr.le]
    rw [← ofReal_norm r,Real.norm_of_nonneg hr.le]
  · rw [ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 10),ENNReal.ofReal_ofNat,ENNReal.ofReal_pow (norm_nonneg _),ofReal_norm]

/-- The squared physical polar gradient of the complete field is bounded
by the reduced energy with exactly one annulus-radius loss. -/
theorem trapped_physical_gradient (a d : ℝ) (v : RayL2) {M : ℝ} (hM : 2 ≤ M)
    (hI : Integrable (trapDensity (fullField a d v)) μ) :
    let g := fullField a d v
    IntegrableOn (fun r => (r*‖deriv g r‖)^2) (Ioi 0) ∧
      (∫ r in Ioi (0:ℝ), (r*‖deriv g r‖)^2) ≤ (73728*Real.pi+20)*M*reducedEnergy M v g := by
  let g := fullField a d v
  let E := reducedEnergy M v g
  let H := fun r : ℝ => (1+r^2)⁻¹
  let A := a^2+d^2
  have hH : Integrable H volume := integrable_inv_one_add_sq
  have bH : (∫ r, H r ∂μ) ≤ Real.pi := (setIntegral_le_integral hH (Eventually.of_forall (fun r => by dsimp [H]; positivity))).trans_eq integral_univ_inv_one_add_sq
  obtain ⟨iV,bV⟩ := field_grad v
  let F := fun r : ℝ => (r*‖deriv g r‖)^2
  let B := fun r : ℝ => (64*A)*H r+2*(r*‖fieldGradient v r‖)^2
  have hAnn : 0 ≤ A := by dsimp [A]; positivity
  have iB : Integrable B μ := (hH.integrableOn.const_mul (64*A)).add (iV.const_mul 2)
  have mF : Measurable F := (measurable_id.mul (measurable_deriv g).norm).pow_const 2
  have diff (r : ℝ) : DifferentiableAt ℝ (threshold a d) r := by
    unfold threshold
    simp only [Complex.mk_eq_add_mul_I]
    exact ((((ratio_jet r).const_mul a).mul (wdiff r).hasDerivAt).ofReal_comp.add
      (((wdiff r).hasDerivAt.const_mul d).ofReal_comp.mul_const Complex.I)).differentiableAt
  have bd : ∀ᵐ r ∂μ, F r ≤ B r := by
    filter_upwards [ae_hasDerivAt_rayField v,ae_restrict_mem (μ:=volume) (measurableSet_Ioi (a:=(0:ℝ)))] with r hv hr
    have h : deriv g r = deriv (threshold a d) r + fieldGradient v r := ((diff r).hasDerivAt.add hv).deriv
    dsimp [F,B]
    rw [h]
    have h₁ := mul_le_mul_of_nonneg_left (plus_sq (deriv (threshold a d) r) (fieldGradient v r)) (sq_nonneg r)
    nlinarith only [h₁,thresh_deriv a d r]
  have iF : Integrable F μ := iB.mono' mF.aestronglyMeasurable (bd.mono fun r hh => (Real.norm_of_nonneg (sq_nonneg _)).symm ▸ hh)
  refine ⟨iF,(integral_mono_ae iF iB bd).trans ?_⟩
  change (∫ r, 64*A*H r+2*(r*‖fieldGradient v r‖)^2 ∂μ) ≤ (73728*Real.pi+20)*M*E
  rw [integral_add (hH.integrableOn.const_mul (64*A)) (iV.const_mul 2),integral_const_mul,integral_const_mul]
  have eV : ‖v‖^2 ≤ E := by
    have hJ : 0 ≤ ∫ r, trapDensity g r ∂μ := integral_nonneg (mom_nn g)
    dsimp only [E,reducedEnergy]
    linarith [div_nonneg hJ (by positivity : 0 ≤ 18*M^4)]
  have eA : A ≤ 1152*M*E := trapped_threshold_coefficients a d v hM hI
  have e0 := (sq_nonneg ‖v‖).trans eV
  nlinarith only [bV,eV,mul_le_mul_of_nonneg_right hM e0,
    mul_le_mul_of_nonneg_left bH (by positivity : 0 ≤ 64*A),
    mul_le_mul_of_nonneg_right eA Real.pi_pos.le,e0]

/-- Hardy mass of the complete field, including the two resonant directions. -/
theorem trapped_hardy (a d : ℝ) (v : RayL2) {M : ℝ} (hM : 2 ≤ M)
    (hI : Integrable (trapDensity (fullField a d v)) μ) :
    let g := fullField a d v
    IntegrableOn (fun r => ‖g r‖^2) (Ioi 0) ∧
      (∫ r in Ioi (0:ℝ), ‖g r‖^2) ≤ (2304*Real.pi+8)*M*reducedEnergy M v g := by
  let g := fullField a d v
  let D := reducedEnergy M v g
  let H := fun r : ℝ => (1+r^2)⁻¹
  let A := a^2+d^2
  have hH : Integrable H volume := integrable_inv_one_add_sq
  have bH : (∫ r, H r ∂μ) ≤ Real.pi := (setIntegral_le_integral hH (Eventually.of_forall (fun r => by dsimp [H]; positivity))).trans_eq integral_univ_inv_one_add_sq
  have mV : Measurable (rayField v) := (continuous_primitive v).measurable.div Complex.continuous_ofReal.measurable
  have hv : IntegrableOn (fun r => ‖rayField v r‖^2) (Ioi 0) ∧
      (∫r in Ioi (0:ℝ), ‖rayField v r‖^2) ≤ 4*‖v‖^2 := by
    apply real_L2 mV.norm (by positivity)
    simp only [enorm_norm,ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 4),ENNReal.ofReal_ofNat,
      ENNReal.ofReal_pow (norm_nonneg _),ofReal_norm]
    exact (rayField_hardy v).trans (mul_le_mul_right ((setLIntegral_le_lintegral _ _).trans_eq (total_energy v)) _)
  let B := fun r : ℝ => 2*A*H r+2*‖rayField v r‖^2
  have iB : Integrable B μ := (hH.integrableOn.const_mul (2*A)).add (hv.1.const_mul 2)
  have bd (r : ℝ) : ‖g r‖^2 ≤ B r := by
    have h := pow_le_pow_left₀ (abs_nonneg _) (ratio_le r) 2
    simp only [sq_abs,one_pow] at h
    have h' : (a*scaleRatio r)^2+d^2 ≤ A := by dsimp [A]; nlinarith only [mul_le_mul_of_nonneg_left h (sq_nonneg a)]
    have h'' : ‖threshold a d r‖^2 ≤ A*H r := by
      rw [thresh_sq,div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_right h' (by positivity)
    dsimp only [g,fullField,B]
    linarith [plus_sq (threshold a d r) (rayField v r)]
  have iG : Integrable (fun r => ‖g r‖^2) μ := iB.mono' ((measurable_fullField a d v).norm.pow_const 2).aestronglyMeasurable
    (Eventually.of_forall fun r => (Real.norm_of_nonneg (sq_nonneg _)).symm ▸ bd r)
  refine ⟨iG,(integral_mono iG iB bd).trans ?_⟩
  change (∫r, 2*A*H r+2*‖rayField v r‖^2 ∂μ) ≤ (2304*Real.pi+8)*M*D
  rw [integral_add (hH.integrableOn.const_mul (2*A)) (hv.1.const_mul 2),integral_const_mul,integral_const_mul]
  have vD : ‖v‖^2 ≤ D := by
    have hJ : 0 ≤ ∫r,trapDensity g r ∂μ := integral_nonneg (mom_nn g)
    dsimp only [D,reducedEnergy]
    linarith [div_nonneg hJ (by positivity : 0 ≤ 18*M^4)]
  have d0 := (sq_nonneg ‖v‖).trans vD
  have aD : A ≤ 1152*M*D := trapped_threshold_coefficients a d v hM hI
  have hA : 0 ≤ A := by unfold A; positivity
  nlinarith only [hv.2,vD,mul_le_mul_of_nonneg_right hM d0,d0,
    mul_le_mul_of_nonneg_left bH (show 0 ≤ 2*A by positivity),mul_le_mul_of_nonneg_right aD Real.pi_pos.le]

open HBL.TypeIIDynamicSelection.QuadraticLensDynamics
open HBL.TypeIIDynamicSelection.QuadraticLocalHessian

/-- On the actual error field, a finite variance suffices for all three spatial
norms in the integrated local Hessian drift estimate. -/
theorem trapped_local_hessian_drift (U : ℝ → ℝ → ℂ) (a d : ℝ) (v : RayL2) {s l C : ℝ}
    (hs : 4 ≤ s) (hl : 0 ≤ l) (hl' : l ≤ s^(-(2/3):ℝ)) (hb : clockB s ≤ l) (hC : 0 ≤ C)
    (hjet : ∀ r, 0 < r → DifferentiableAt ℝ (fun t => U t r) s ∧
      DifferentiableAt ℝ (fun t => multiplier U t r) s ∧
      ‖U s r‖^2 ≤ C*(weight r+l) ∧ s*‖U s r‖*‖deriv (fun t => U t r) s‖ ≤ C*l ∧
      |multiplier U s r| ≤ C*(weight r+l) ∧ s*|deriv (fun t => multiplier U t r) s| ≤ C*l)
    (hI : Integrable (trapDensity (fullField a d v)) μ)
    (meas : AEStronglyMeasurable (fun r => r^2*|s*deriv (fun t => form U t r (fullField a d v r)) s|) μ) :
    let g := fullField a d v
    let F := fun r => r^2*|s*deriv (fun t => form U t r (g r)) s|
    Integrable F μ ∧ (∫r, F r ∂μ) ≤
      72*C^2*s^(-(1/6):ℝ)*((2304*Real.pi+2324)*reducedEnergy (Real.sqrt s) v g) := by
  let g := fullField a d v
  let M := Real.sqrt s
  let D := reducedEnergy M v g
  let K := 2304*Real.pi+2324
  have s0 : 0 ≤ s := by linarith
  have m2 : M^2=s := Real.sq_sqrt s0
  have hM : 2 ≤ M := by nlinarith [Real.sqrt_nonneg s]
  have m0 : 0 ≤ M := by linarith
  have j0 : 0 ≤ ∫r,trapDensity g r ∂μ := integral_nonneg (mom_nn g)
  have d0 : 0 ≤ D := by dsimp [D,reducedEnergy]; positivity
  have k0 : 0 ≤ K := by dsimp [K]; positivity
  obtain ⟨i0,n0⟩ := trapped_hardy a d v hM hI
  obtain ⟨i2,n2⟩ := trapped_physical_mass a d v hM hI
  apply integrated_local_hessian_drift U g (by linarith) hl hl' hb hC (mul_nonneg k0 d0) hjet meas i0 i2 hI
  · rw [←Real.sqrt_eq_rpow]
    change _ ≤ M*(K*D)
    change _ ≤ (2304*Real.pi+8)*M*D at n0
    nlinarith only [n0,mul_nonneg m0 d0]
  · change _ ≤ 2324*M^2*D at n2
    rw [m2] at n2
    dsimp only [K]
    nlinarith only [n2,mul_nonneg (mul_nonneg Real.pi_pos.le s0) d0]
  · have h : (∫r,trapDensity g r ∂μ) ≤ 18*M^4*D := by
      dsimp only [D,reducedEnergy]
      have hz : 0 < 18*M^4 := by positivity
      field_simp
      nlinarith only [mul_nonneg hz.le (sq_nonneg ‖v‖)]
    rw [show M^4=s^2 by rw [←m2]; ring] at h
    change (∫r,trapDensity g r ∂μ) ≤ s^2*(K*D)
    dsimp only [K]
    nlinarith only [h,mul_nonneg (sq_nonneg s) d0,mul_nonneg (mul_nonneg Real.pi_pos.le (sq_nonneg s)) d0]

/-- Morrey bound for the same trapped field, including its two zero modes. -/
theorem trapped_pointwise (a d : ℝ) (v : RayL2) {M : ℝ} (hM : 2 ≤ M)
    (hI : Integrable (trapDensity (fullField a d v)) μ) {r : ℝ} (hr : 0 < r) :
    ‖fullField a d v r‖ ≤ Real.sqrt (2306*M*reducedEnergy M v (fullField a d v))/Real.sqrt r := by
  let D := reducedEnergy M v (fullField a d v)
  have vD : ‖v‖^2 ≤ D := by
    dsimp [D,reducedEnergy]
    linarith [div_nonneg (integral_nonneg (μ:=μ) (mom_nn (fullField a d v))) (by positivity : 0 ≤ 18*M^4)]
  have d0 := (sq_nonneg _).trans vD
  have h := pow_le_pow_left₀ (abs_nonneg _) (ratio_le r) 2
  simp only [sq_abs,one_pow] at h
  have ratio : (a*scaleRatio r)^2+d^2 ≤ a^2+d^2 := by nlinarith only [mul_le_mul_of_nonneg_left h (sq_nonneg a)]
  have t : r*‖threshold a d r‖^2 ≤ a^2+d^2 := by
    rw [thresh_sq,←mul_div_assoc]
    apply (div_le_iff₀ (by positivity)).2
    nlinarith only [mul_le_mul_of_nonneg_left ratio hr.le,
      mul_le_mul_of_nonneg_right (show r≤1+r^2 by nlinarith [sq_nonneg (r-1)]) (show 0 ≤ a^2+d^2 by positivity)]
  have hsq : r*‖fullField a d v r‖^2 ≤ 2306*M*D := by
    dsimp only [fullField]
    have aD : a^2+d^2 ≤ 1152*M*D := trapped_threshold_coefficients a d v hM hI
    nlinarith only [t,mul_le_mul_of_nonneg_left (plus_sq (threshold a d r) (rayField v r)) hr.le,
      field_sq_bound (q:=v) le_rfl hr,vD,aD,mul_le_mul_of_nonneg_right hM d0,d0]
  apply (le_div_iff₀ (Real.sqrt_pos.mpr hr)).2
  apply (Real.le_sqrt (by positivity) (show 0 ≤ 2306*M*D by positivity)).2
  rwa [mul_pow,Real.sq_sqrt hr.le,mul_comm]

#print axioms trapped_pointwise

#print axioms trapped_local_hessian_drift

#print axioms trapped_physical_gradient
#print axioms trapped_physical_mass
#print axioms trapped_threshold_coefficients
end HBL.TypeIIDynamicSelection.QuadraticTrapCoercivity
