import HBL.TypeIIDynamicSelection.QuadraticPotentialWeakDerivative
import HBL.TypeIIDynamicSelection.QuadraticRadialMorrey

/-! Spatial Sobolev and local time estimates on the actual Hartree source. -/
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal Topology InnerProductSpace
namespace HBL.TypeIIDynamicSelection.QuadraticPhysicalForcing
open HBL.Modulation.AffineTail HBL.Modulation.Monopole
open HBL.TypeIIDynamicSelection.TerminalMassRigidity HBL.TypeIIDynamicSelection.QuadraticTypeII
open HBL.TypeIIDynamicSelection.RadialWeakNonlinearity HBL.TypeIIDynamicSelection.QuadraticPhysicalPotential
open HBL.TypeIIDynamicSelection.QuadraticQuarticDerivative HBL.TypeIIDynamicSelection.QuadraticRadialHardy
open HBL.TypeIIDynamicSelection.QuadraticRadialPotentialL2 HBL.TypeIIDynamicSelection.QuadraticPotentialWeakDerivative
open HBL.TypeIIDynamicSelection.QuadraticWeakLimit HBL.TypeIIDynamicSelection.QuadraticRadialMorrey

private abbrev μ : Measure ℝ := volume.restrict (Ioi 0)
private abbrev C := 2*Real.pi*hartreeKappa
private def K := |C| * (2*rowMass+8)
private theorem K_nonneg : 0 ≤ K := mul_nonneg (abs_nonneg _) (by linarith [rowMass_nonneg])
def forcingConstantSq : ℝ := 646 * C^2 * mellinMass.toReal^2 + 180*K^2

private theorem potential_deriv_ae {q : RayL2} {M U : ℝ} (hM : 0 < M) (hU : 0 < U)
    (hq : ‖q‖ ≤ M) (hu : ∀ r : ℝ, 0 < r → ‖rayField q r‖ ≤ U) :
    ∀ᵐ r ∂μ, HasDerivAt (radialHartreePotential (quartic q)) (radialHartreePotential (eulerQuartic q) r / r) r := by
  have hloc (a b : ℝ) (ha : 0 < a) (hab : a ≤ b) : ∀ᵐ r : ℝ, r ∈ Ioo a b →
      HasDerivAt (radialHartreePotential (quartic q)) (radialHartreePotential (eulerQuartic q) r/r) r := by
    have hi := (potential_euler_interval hM hU hq hu ha hab).1
    filter_upwards [hi.ae_hasDerivAt_integral] with r hr hmem
    have h := (hr (uIcc_of_le hab ▸ ⟨hmem.1.le,hmem.2.le⟩) a (by simp)).add_const (radialHartreePotential (quartic q) a)
    apply h.congr_of_eventuallyEq
    filter_upwards [isOpen_Ioo.mem_nhds hmem] with y hy
    rw [(potential_euler_interval hM hU hq hu ha hy.1.le).2,sub_add_cancel]
  have hn (n : ℕ) := hloc (1/((n:ℝ)+1)) (n+1) (by positivity) (by
    apply (div_le_iff₀ (by positivity : (0:ℝ) < n+1)).mpr
    nlinarith [sq_nonneg (n:ℝ)])
  filter_upwards [ae_restrict_of_ae (s:=Ioi (0:ℝ)) (ae_all_iff.mpr hn),ae_restrict_mem (μ:=volume) (measurableSet_Ioi (a:=(0:ℝ)))] with r hr hpos
  change 0 < r at hpos
  obtain ⟨n,hn⟩ := exists_nat_gt (max (1/r) r)
  apply hr n
  constructor
  · apply (one_div_lt (by positivity) hpos).mpr
    linarith [le_max_left (1/r) r]
  · linarith [le_max_right (1/r) r]

private def cube (u : ℝ → ℂ) (r : ℝ) := ‖u r‖^2 • u r
private theorem force_eq (q : RayL2) :
    complexRadialHartreeNonlinearity (rayField q) = fun r => radialHartreePotential (quartic q) r • cube (rayField q) r := by
  ext r : 1
  change _ = radialHartreePotential (fun y => ‖rayField q y‖^4) r • cube (rayField q) r
  simp only [complexRadialHartreeNonlinearity,cube,Complex.real_smul,mul_assoc]

/-- This locally absolutely continuous representative has the physical nonlinearity's weak derivative. -/
theorem physical_forcing_locally_AC {q : RayL2} {M U a b : ℝ} (hM : 0 < M) (hU : 0 < U)
    (hq : ‖q‖ ≤ M) (hu : ∀ r : ℝ, 0 < r → ‖rayField q r‖ ≤ U) (ha : 0 < a) (hab : a ≤ b) :
    AbsolutelyContinuousOnInterval (complexRadialHartreeNonlinearity (rayField q)) a b := by
  have h := rayField_locally_AC q ha hab
  have hnorm := lipschitzWith_one_norm.comp_absolutelyContinuousOnInterval h
  have hs := (hnorm.fun_mul hnorm).fun_smul h
  rw [force_eq]
  apply ((potential_locally_AC hM hU hq hu ha hab).fun_smul hs).congr
  intro r _
  simp [cube,sq]

theorem ae_force_differentiable {q : RayL2} {M U : ℝ} (hM : 0 < M) (hU : 0 < U)
    (hq : ‖q‖ ≤ M) (hu : ∀ r : ℝ, 0 < r → ‖rayField q r‖ ≤ U) :
    ∀ᵐ r ∂μ, DifferentiableAt ℝ (complexRadialHartreeNonlinearity (rayField q)) r := by
  filter_upwards [ae_hasDerivAt_rayField q,potential_deriv_ae hM hU hq hu] with r hd hp
  rw [force_eq]
  exact (hp.smul (hd.norm_sq.smul hd)).differentiableAt

private theorem spatial_pointwise {q : RayL2} {M U : ℝ} (hM : 0 < M) (hU : 0 < U)
    (hq : ‖q‖ ≤ M) (hu : ∀ r : ℝ, 0 < r → ‖rayField q r‖ ≤ U) :
    ∀ᵐ r ∂μ, r * ‖deriv (complexRadialHartreeNonlinearity (rayField q)) r‖ ≤
      U^3 * |radialHartreePotential (eulerQuartic q) r| + (3*K*M^2*U^4) * (r*‖fieldGradient q r‖) := by
  filter_upwards [ae_hasDerivAt_rayField q,potential_deriv_ae hM hU hq hu,
    ae_restrict_mem (μ:=volume) (measurableSet_Ioi (a:=(0:ℝ)))] with r hd hp hr
  change 0 < r at hr
  let u := rayField q r
  let d := fieldGradient q r
  let c := ‖u‖^2 • d + (2*⟪u,d⟫_ℝ) • u
  have hc : HasDerivAt (cube (rayField q)) c r := hd.norm_sq.smul hd
  have hc_bound : ‖c‖ ≤ 3*‖u‖^2*‖d‖ := by
    apply (norm_add_le ..).trans
    simp only [norm_smul,Real.norm_of_nonneg (sq_nonneg _),norm_mul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2),Real.norm_eq_abs]
    nlinarith only [mul_le_mul_of_nonneg_right (abs_real_inner_le_norm u d) (by positivity : 0 ≤ 2*‖u‖)]
  have hcube : ‖cube (rayField q) r‖ = ‖u‖^3 := by
    rw [cube,norm_smul,Real.norm_of_nonneg (sq_nonneg _)]
    dsimp only [u]
    ring
  have hder : HasDerivAt (complexRadialHartreeNonlinearity (rayField q))
      (radialHartreePotential (quartic q) r • c + (radialHartreePotential (eulerQuartic q) r / r) • cube (rayField q) r) r := by
    rw [force_eq]
    exact hp.fun_smul hc
  have hn := (norm_add_le _ _ : ‖radialHartreePotential (quartic q) r • c +
    (radialHartreePotential (eulerQuartic q) r/r) • cube (rayField q) r‖ ≤ _)
  simp only [norm_smul,Real.norm_eq_abs,abs_div,abs_of_pos hr,hcube] at hn
  have hp0 : |radialHartreePotential (quartic q) r| ≤ K*M^2*U^2 := full_potential_sup_bound hM hU hq hu hr
  have hc0 : ‖c‖ ≤ 3*U^2*‖d‖ := hc_bound.trans (by gcongr; exact hu r hr)
  have hc1 := mul_le_mul hp0 hc0 (norm_nonneg _) (by have := K_nonneg; positivity)
  have hx := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hu r hr) 3)
    (div_nonneg (abs_nonneg (radialHartreePotential (eulerQuartic q) r)) hr.le)
  rw [hder.deriv]
  calc
    _ ≤ r * ((K*M^2*U^2)*(3*U^2*‖d‖) + (|radialHartreePotential (eulerQuartic q) r|/r)*U^3) :=
      mul_le_mul_of_nonneg_left (hn.trans (add_le_add hc1 hx)) hr.le
    _ = _ := by dsimp only [d]; field_simp; ring

private theorem eulerMeas (q : RayL2) : Measurable (eulerQuartic q) := by
  have h : Measurable (rayField q) := (continuous_primitive q).measurable.div Complex.continuous_ofReal.measurable
  exact (h.norm.pow_const 4).add (measurable_id.mul (measurable_deriv _))
theorem potentialMeas (g : ℝ → ℝ) (hg : Measurable g) : Measurable (radialHartreePotential g) := by
  have hm : Measurable (fun p : ℝ × ℝ => p.2*hartreeRadialLog p.1 p.2*g p.2) := by unfold hartreeRadialLog; fun_prop
  exact (measurable_const.div measurable_id).mul ((hm.stronglyMeasurable.integral_prod_right' (ν:=μ)).measurable)

theorem real_L2 {g : ℝ → ℝ} {B : ℝ} (hg : Measurable g) (hB : 0 ≤ B)
    (h : (∫⁻ r, ‖g r‖ₑ^2 ∂μ) ≤ ENNReal.ofReal B) :
    IntegrableOn (fun r => (g r)^2) (Ioi (0:ℝ)) ∧ (∫ r in Ioi (0:ℝ), (g r)^2) ≤ B := by
  have he (r : ℝ) : ENNReal.ofReal ((g r)^2) = ‖g r‖ₑ^2 := by
    rw [← sq_abs (g r),ENNReal.ofReal_pow (abs_nonneg _) 2,← Real.norm_eq_abs,ofReal_norm]
  have hi : IntegrableOn (fun r => (g r)^2) (Ioi (0:ℝ)) := by
    refine ⟨(hg.pow_const 2).aestronglyMeasurable,?_⟩
    change (∫⁻ r, ‖(g r)^2‖ₑ ∂μ) < ⊤
    simpa only [sq,enorm_mul] using h.trans_lt ENNReal.ofReal_lt_top
  refine ⟨hi,(ENNReal.ofReal_le_ofReal_iff hB).mp ?_⟩
  rw [ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall fun _ => sq_nonneg _)]
  simpa only [he] using h

private theorem euler_L2 {q : RayL2} {M U : ℝ} (hM : 0 < M) (hU : 0 < U)
    (hq : ‖q‖ ≤ M) (hu : ∀ r : ℝ, 0 < r → ‖rayField q r‖ ≤ U) :
    IntegrableOn (fun r => (radialHartreePotential (eulerQuartic q) r)^2) (Ioi (0:ℝ)) ∧
      (∫ r in Ioi (0:ℝ), (radialHartreePotential (eulerQuartic q) r)^2) ≤ C^2 * mellinMass.toReal^2 * (323*M^6*U^2) := by
  apply real_L2 (potentialMeas _ (eulerMeas q)) (by positivity)
  convert full_euler_potential_L2 hM hU hq hu using 1
  rw [ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_mul (sq_nonneg _),← sq_abs C,ENNReal.ofReal_pow (abs_nonneg _) 2,
    ← Real.norm_eq_abs,ofReal_norm,ENNReal.ofReal_pow ENNReal.toReal_nonneg 2,ENNReal.ofReal_toReal mellinMass_lt_top.ne]

private theorem gradient_L2 (q : RayL2) :
    IntegrableOn (fun r => (r*‖fieldGradient q r‖)^2) (Ioi (0:ℝ)) ∧
      (∫ r in Ioi (0:ℝ), (r*‖fieldGradient q r‖)^2) ≤ 10*‖q‖^2 := by
  have hf : Measurable (rayField q) := (continuous_primitive q).measurable.div Complex.continuous_ofReal.measurable
  have hg : Measurable (fieldGradient q) := ((Lp.stronglyMeasurable q).measurable.sub hf).div Complex.continuous_ofReal.measurable
  apply real_L2 (measurable_id.mul hg.norm) (by positivity)
  convert physical_gradient_energy q using 1
  · apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioi (a:=(0:ℝ)))] with r hr
    change 0 < r at hr
    change ‖r * ‖fieldGradient q r‖‖ₑ^2 = ENNReal.ofReal (r^2) * ‖fieldGradient q r‖ₑ^2
    simp only [enorm_mul,enorm_norm,mul_pow,ENNReal.ofReal_pow hr.le]
    rw [← ofReal_norm r,Real.norm_of_nonneg hr.le]
  · rw [ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 10),ENNReal.ofReal_ofNat,ENNReal.ofReal_pow (norm_nonneg _),ofReal_norm]

def forcingEnergy (q : RayL2) (r : ℝ) := (r*‖deriv (complexRadialHartreeNonlinearity (rayField q)) r‖)^2

/-- Squared polar L² derivative estimate for the actual untruncated complex forcing. -/
theorem physical_forcing_gradient_L2 {q : RayL2} {M U : ℝ} (hM : 0 < M) (hU : 0 < U)
    (hq : ‖q‖ ≤ M) (hu : ∀ r : ℝ, 0 < r → ‖rayField q r‖ ≤ U) :
    IntegrableOn (forcingEnergy q) (Ioi (0:ℝ)) ∧
      (∫ r in Ioi (0:ℝ), forcingEnergy q r) ≤ forcingConstantSq * M^6 * U^8 := by
  obtain ⟨hi,hv⟩ := euler_L2 hM hU hq hu
  obtain ⟨hg,hb⟩ := gradient_L2 q
  let A := 2*U^6
  let B := 2*(3*K*M^2*U^4)^2
  let g (r : ℝ) := A*(radialHartreePotential (eulerQuartic q) r)^2 + B*(r*‖fieldGradient q r‖)^2
  have hgi : IntegrableOn g (Ioi 0) := (hi.const_mul A).add (hg.const_mul B)
  have hh : ∀ᵐ r ∂μ, forcingEnergy q r ≤ g r := by
    filter_upwards [spatial_pointwise hM hU hq hu,ae_restrict_mem (μ:=volume) (measurableSet_Ioi (a:=(0:ℝ)))] with r h hr
    have hsq := pow_le_pow_left₀ (mul_nonneg hr.le (norm_nonneg _)) h 2
    have hs := sq_nonneg (U^3*|radialHartreePotential (eulerQuartic q) r|-(3*K*M^2*U^4)*(r*‖fieldGradient q r‖))
    dsimp only [forcingEnergy,g,A,B]
    nth_rw 1 [← sq_abs (radialHartreePotential (eulerQuartic q) r)]
    nlinarith only [hsq,hs]
  have hmeas : Measurable (forcingEnergy q) := (measurable_id.mul (measurable_deriv _).norm).pow_const 2
  have hforce := hgi.mono' hmeas.aestronglyMeasurable (hh.mono fun r h => by simpa only [forcingEnergy,Real.norm_of_nonneg (sq_nonneg _)] using h)
  refine ⟨hforce,(integral_mono_ae hforce hgi hh).trans ?_⟩
  dsimp only [g]
  rw [integral_add (hi.const_mul A) (hg.const_mul B),integral_const_mul,integral_const_mul]
  have h1 := mul_le_mul_of_nonneg_left hv (show 0 ≤ A by dsimp [A]; positivity)
  have h2 := mul_le_mul_of_nonneg_left (hb.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) hq 2) (by norm_num))) (show 0 ≤ B by dsimp [B]; positivity)
  dsimp only [A,B,forcingConstantSq] at *
  nlinarith only [h1,h2]


def forcingNorm (q : RayL2) := Real.sqrt (∫ r in Ioi (0:ℝ), forcingEnergy q r)
private def peakBound (q : RayL2) := Real.sqrt (Real.sqrt (1+(fieldSupFourth q).toReal))
private theorem peak_pos (q : RayL2) : 0 < peakBound q := by unfold peakBound; positivity
private theorem peak_pow (q : RayL2) : peakBound q ^4 = 1+(fieldSupFourth q).toReal := by
  rw [show 4 = 2*2 by decide,pow_mul,peakBound,Real.sq_sqrt (Real.sqrt_nonneg _),Real.sq_sqrt (by positivity)]
private theorem peak_dom {q : RayL2} (hfin : fieldSupFourth q ≠ ⊤) {r : ℝ} (hr : 0 < r) :
    ‖rayField q r‖ ≤ peakBound q := by
  have h := le_iSup (fun s : Ioi (0:ℝ) => ‖rayField q s‖ₑ^4) (⟨r,hr⟩ : Ioi (0:ℝ))
  have hv := ENNReal.toReal_mono hfin h
  change (‖rayField q r‖ₑ^4).toReal ≤ (fieldSupFourth q).toReal at hv
  rw [ENNReal.toReal_pow,toReal_enorm] at hv
  by_contra! hgt
  have hbad := pow_lt_pow_left₀ hgt (peak_pos q).le (by decide : (4:ℕ) ≠ 0)
  rw [peak_pow] at hbad
  linarith

private theorem forcingNorm_le {q : RayL2} {M : ℝ} (hM : 0 < M) (hq : ‖q‖ ≤ M) :
    ENNReal.ofReal (forcingNorm q) ≤ ENNReal.ofReal ((1+Real.sqrt forcingConstantSq)*M^3) * (1+fieldSupFourth q) := by
  let D := (1+Real.sqrt forcingConstantSq)*M^3
  have hD : 0 < D := by unfold D; positivity
  by_cases hfin : fieldSupFourth q = ⊤
  · simp [hfin,ENNReal.mul_top,ne_of_gt (ENNReal.ofReal_pos.mpr hD),D] at *
  · have h := (physical_forcing_gradient_L2 hM (peak_pos q) hq (fun _ hr => peak_dom hfin hr)).2
    have h0 : 0 ≤ forcingConstantSq := by unfold forcingConstantSq; positivity
    have hh : forcingNorm q ≤ Real.sqrt forcingConstantSq*M^3*(peakBound q)^4 := by
      apply Real.sqrt_le_iff.mpr
      refine ⟨by positivity, h.trans_eq ?_⟩
      rw [mul_pow,mul_pow,Real.sq_sqrt h0]
      ring
    have hd : forcingNorm q ≤ D*(1+(fieldSupFourth q).toReal) := by
      rw [peak_pow] at hh
      apply hh.trans
      dsimp [D]
      nlinarith only [mul_nonneg (show 0 ≤ M^3 by positivity) (show 0 ≤ 1+(fieldSupFourth q).toReal by positivity)]
    have he := ENNReal.ofReal_le_ofReal hd
    rw [ENNReal.ofReal_mul hD.le,ENNReal.ofReal_add zero_le_one ENNReal.toReal_nonneg,ENNReal.ofReal_one,
      ENNReal.ofReal_toReal hfin] at he
    exact he

/-- The time integral of the actual spatial L² norm is finite on each compact
subinterval of a physical Strichartz trajectory. -/
theorem local_forcing_norm_lintegral {Q : ℝ → RayL2} {t₀ T M a b : ℝ} (hM : 0 < M)
    (henergy : ∀ t ∈ Ioo t₀ T, ‖Q t‖ ≤ M) (hS : localStrichartz Q t₀ T)
    (ha : t₀ < a) (hab : a < b) (hb : b < T) :
    (∫⁻ t in Icc a b, ENNReal.ofReal (forcingNorm (Q t))) < ⊤ := by
  calc
    _ ≤ ∫⁻ t in Icc a b, ENNReal.ofReal ((1+Real.sqrt forcingConstantSq)*M^3)*(1+fieldSupFourth (Q t)) := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem (measurableSet_Icc (a:=a) (b:=b))] with t ht
      exact forcingNorm_le hM (henergy t ⟨ha.trans_le ht.1,ht.2.trans_lt hb⟩)
    _ < ⊤ := by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,lintegral_add_left measurable_const]
      apply ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      apply ENNReal.add_lt_top.mpr
      exact ⟨by simp,local_peak_fourth_integral hM henergy hS ha hab hb⟩

#print axioms physical_forcing_locally_AC
#print axioms physical_forcing_gradient_L2
#print axioms local_forcing_norm_lintegral
end HBL.TypeIIDynamicSelection.QuadraticPhysicalForcing
