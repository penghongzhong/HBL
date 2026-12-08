import HBL.TypeIIDynamicSelection.RadialWeakNonlinearity
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! The radial Riesz integral at positive radii approaches the on-axis
three-dimensional convolution moment to second order. -/
noncomputable section
open MeasureTheory Set Filter
open scoped Topology
namespace HBL.TypeIIDynamicSelection.QuadraticCentralPotential
open HBL.Modulation.Monopole HBL.Modulation.AffineTail
open HBL.TypeIIDynamicSelection.RadialWeakNonlinearity

def c : ℝ := 2 * Real.pi * hartreeKappa
private def K (z : ℝ) := z * hartreeRadialLog 1 z
def centralMoment (f : ℝ → ℝ) := 2*c * ∫ y in Ioi (0:ℝ), f y

private theorem log_cubic {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1/2) :
    |Real.log (1+t)-Real.log (1-t)-2*t| ≤ 4*t^3 := by
  let F := fun y : ℝ => Real.log (1+y)-Real.log (1-y)-2*y
  let G := fun y : ℝ => 2*y^2/(1-y^2)
  have hd (x : ℝ) (hx : x ∈ Icc 0 t) : HasDerivAt F (G x) x := by
    have h₁ : 0 < 1+x := by linarith [hx.1]
    have h₂ : 0 < 1-x := by linarith [hx.2]
    have h₃ : 0 < 1-x^2 := by nlinarith [mul_pos h₁ h₂]
    have h := ((((hasDerivAt_id x).const_add 1).log h₁.ne').sub
      (((hasDerivAt_const x (1:ℝ)).sub (hasDerivAt_id x)).log h₂.ne')).sub
        ((hasDerivAt_id x).const_mul 2)
    apply h.congr_deriv
    dsimp [G]
    field_simp
    ring
  obtain ⟨x,hx,he⟩ := exists_hasDerivAt_eq_slope F G ht
    (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
    (fun x hx => hd x ⟨hx.1.le,hx.2.le⟩)
  have hp : x^2 ≤ t^2 := pow_le_pow_left₀ hx.1.le hx.2.le 2
  have ht2 : t^2 ≤ (1/2:ℝ)^2 := pow_le_pow_left₀ ht.le ht' 2
  have hden : 0 < 1-x^2 := by nlinarith
  have hG : 0 ≤ G x := div_nonneg (by positivity) hden.le
  have hGu : G x ≤ 4*t^2 := by
    apply (div_le_iff₀ hden).2
    nlinarith [mul_nonneg (sq_nonneg t) (show 0 ≤ 1-4*x^2 by nlinarith)]
  have hz : F 0 = 0 := by simp [F]
  rw [hz,sub_zero,sub_zero] at he
  have eq : F t = G x*t := (eq_div_iff ht.ne').mp he |>.symm
  change |F t| ≤ _
  rw [eq,abs_of_nonneg (mul_nonneg hG ht.le)]
  nlinarith [mul_le_mul_of_nonneg_right hGu ht.le]

theorem kernel_large_radius {z : ℝ} (hz : 2 < z) : |K z-2| ≤ 4/z^2 := by
  have h : 0 < z := by linarith
  have hsmall : z⁻¹ ≤ 1/2 := by rw [← one_div]; exact one_div_le_one_div_of_le (by norm_num) hz.le
  have hi := log_cubic (inv_pos.mpr h) hsmall
  have hlog : hartreeRadialLog 1 z = Real.log (1+z⁻¹)-Real.log (1-z⁻¹) := by
    rw [← Real.log_div (by positivity) (by linarith : 1-z⁻¹ ≠ 0)]
    unfold hartreeRadialLog
    rw [abs_of_neg (by linarith : 1-z < 0)]
    congr 1
    rw [neg_sub]
    apply (div_eq_div_iff (by linarith : z-1 ≠ 0) (by linarith : 1-z⁻¹ ≠ 0)).2
    field_simp
    ring
  rw [show K z-2 = z*(Real.log (1+z⁻¹)-Real.log (1-z⁻¹)-2*z⁻¹) by
    unfold K; rw [hlog]; field_simp,abs_mul,abs_of_pos h]
  calc
    _ ≤ z*(4*(z⁻¹)^3) := mul_le_mul_of_nonneg_left hi h.le
    _ = _ := by field_simp

def nearWeight (z : ℝ) := (Ioc (0:ℝ) 2).indicator (fun x => 8*row 1 x+4) z
private theorem nearWeight_int : IntegrableOn nearWeight (Ioi 0) := by
  have h₁ := unit_row_integrable.mono_set (show Ioc (0:ℝ) 2 ⊆ Ioi 0 from fun _ h => h.1)
  have h₂ : IntegrableOn (fun _ : ℝ => (4:ℝ)) (Ioc (0:ℝ) 2) := by
    exact integrableOn_const (by simp)
  exact ((integrable_indicator_iff measurableSet_Ioc).2 ((h₁.const_mul 8).add h₂)).integrableOn

private theorem nearWeight_nn (z : ℝ) : 0 ≤ nearWeight z := by
  unfold nearWeight
  by_cases hz : z ∈ Ioc (0:ℝ) 2
  · rw [indicator_of_mem hz]
    have h := div_nonneg (hartreeRadialLog_nonneg 1 z zero_lt_one hz.1) hz.1.le
    dsimp [row]
    linarith
  · rw [indicator_of_notMem hz]

private theorem rescale (f : ℝ → ℝ) {r : ℝ} (hr : 0 < r) :
    radialHartreePotential f r = c*r * ∫ z in Ioi (0:ℝ), K z * f (r*z) := by
  have h := integral_comp_mul_left_Ioi' (fun y => y * hartreeRadialLog r y * f y) 0 hr
  have he (z : ℝ) : r*z * hartreeRadialLog r (r*z) * f (r*z) = r * (K z * f (r*z)) := by
    unfold K hartreeRadialLog
    rw [show r+r*z=r*(1+z) by ring,show r-r*z=r*(1-z) by ring,abs_mul,
      abs_of_pos hr,mul_div_mul_left _ _ hr.ne', mul_assoc]
    ring
  simp only [he,integral_const_mul,smul_eq_mul,mul_zero] at h
  unfold radialHartreePotential
  rw [← h]
  unfold c
  field_simp

/-- A uniform second-order estimate at the physical origin for signed
radial sources. The constant uses just a positive-ray norm and a moment. -/
theorem physical_center_second_order (f : ℝ → ℝ) (mf : Measurable f) {A r : ℝ}
    (hA : 0 ≤ A) (hr : 0 < r) (hf : IntegrableOn f (Ioi 0))
    (hbound : ∀ y, 0 < y → |f y| ≤ A*y)
    (hweighted : IntegrableOn (fun y => |f y|/y^2) (Ioi 0)) :
    |radialHartreePotential f r-centralMoment f| ≤
      (c*(A*(∫ z in Ioi (0:ℝ), nearWeight z)+4*∫ y in Ioi (0:ℝ), |f y|/y^2))*r^2 := by
  let w := fun y : ℝ => |f y|/y^2
  let g := fun z : ℝ => (K z-2)*f (r*z)
  let B := fun z : ℝ => (A*r)*nearWeight z+(4*r^2)*w (r*z)
  have hw : IntegrableOn (fun z => w (r*z)) (Ioi 0) :=
    (integrableOn_Ioi_comp_mul_left_iff w 0 hr).2 (by simpa using hweighted)
  have hB : IntegrableOn B (Ioi 0) := (nearWeight_int.const_mul (A*r)).add (hw.const_mul _)
  have hb (z : ℝ) (hz : 0 < z) : ‖g z‖ ≤ B z := by
    rw [Real.norm_eq_abs]
    dsimp [g,B]
    rw [abs_mul]
    by_cases hx : z ≤ 2
    · have hrw : 0 ≤ row 1 z := div_nonneg (hartreeRadialLog_nonneg _ _ zero_lt_one hz) hz.le
      have hK : 0 ≤ K z := mul_nonneg hz.le (hartreeRadialLog_nonneg _ _ zero_lt_one hz)
      have hKrow : K z*z = row 1 z*z^3 := by unfold K row; field_simp
      have h3 : z^3 ≤ 8 := by nlinarith [pow_le_pow_left₀ hz.le hx 3]
      have hn : |K z-2| *z ≤ nearWeight z := by
        unfold nearWeight
        rw [indicator_of_mem (show z ∈ Ioc (0:ℝ) 2 from ⟨hz,hx⟩)]
        have hc := abs_sub (K z) 2
        rw [abs_of_nonneg hK,abs_of_pos (by norm_num : (0:ℝ)<2)] at hc
        nlinarith [mul_le_mul_of_nonneg_right hc hz.le,mul_le_mul_of_nonneg_left h3 hrw]
      have hpos : 0 ≤ (4*r^2)*w (r*z) := by dsimp [w]; positivity
      nlinarith [mul_le_mul_of_nonneg_left (hbound _ (mul_pos hr hz)) (abs_nonneg (K z-2)),
        mul_le_mul_of_nonneg_right hn (mul_nonneg hA hr.le)]
    · have hn : 0 ≤ A*r*nearWeight z := mul_nonneg (mul_nonneg hA hr.le) (nearWeight_nn z)
      have he : (4/z^2)*|f (r*z)| = (4*r^2)*w (r*z) := by dsimp [w]; field_simp
      linarith [mul_le_mul_of_nonneg_right (kernel_large_radius (lt_of_not_ge hx)) (abs_nonneg (f (r*z)))]
  have hg : IntegrableOn g (Ioi 0) := by
    have mg : Measurable g := by dsimp [g,K,hartreeRadialLog]; fun_prop
    apply hB.mono' mg.aestronglyMeasurable
    filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioi (a:=(0:ℝ)))] with z hz using hb z hz
  have hF : IntegrableOn (fun z => f (r*z)) (Ioi 0) :=
    (integrableOn_Ioi_comp_mul_left_iff f 0 hr).2 (by simpa using hf)
  have hrec : (fun z => K z*f (r*z)) = (fun z => g z+2*f (r*z)) := by funext z; dsimp [g]; ring
  have scaled (v : ℝ → ℝ) : (∫ y in Ioi (0:ℝ), v y) = r*(∫ z in Ioi (0:ℝ), v (r*z)) := by
    simpa only [smul_eq_mul,mul_zero] using (integral_comp_mul_left_Ioi' v 0 hr).symm
  have eq : radialHartreePotential f r-centralMoment f = (c*r)*(∫ z in Ioi (0:ℝ), g z) := by
    rw [rescale f hr,hrec,integral_add hg (hF.const_mul 2),integral_const_mul,centralMoment,scaled f]
    ring
  have hcompare : |∫ z in Ioi (0:ℝ), g z| ≤ ∫ z in Ioi (0:ℝ), B z := by
    rw [← Real.norm_eq_abs]
    apply (norm_integral_le_integral_norm _).trans
    apply integral_mono_ae hg.norm hB
    filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioi (a:=(0:ℝ)))] with z hz using hb z hz
  have eqB : (∫ z in Ioi (0:ℝ), B z) = (A*r)*(∫ z in Ioi (0:ℝ), nearWeight z)+4*r*(∫ y in Ioi (0:ℝ), w y) := by
    dsimp only [B]
    rw [integral_add (nearWeight_int.const_mul _) (hw.const_mul _),integral_const_mul,integral_const_mul,scaled w]
    ring
  have hc : 0 ≤ c*r := by unfold c hartreeKappa; positivity
  rw [eqB] at hcompare
  rw [eq,abs_mul,abs_of_nonneg hc]
  change _ ≤ c*(A*_+4*∫ y in Ioi (0:ℝ), w y)*r^2
  nlinarith [mul_le_mul_of_nonneg_left hcompare hc]

#print axioms physical_center_second_order
end HBL.TypeIIDynamicSelection.QuadraticCentralPotential
