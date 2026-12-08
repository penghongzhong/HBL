import HBL.TypeIIDynamicSelection.QuadraticQuarticDerivative
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.Prod

/-! The locally absolutely continuous radial Hartree potential of the actual
quartic energy-slice density, with its distributional Euler derivative. -/
noncomputable section
open Set MeasureTheory Filter
open scoped ENNReal NNReal Topology
namespace HBL.TypeIIDynamicSelection.QuadraticPotentialWeakDerivative
open HBL.Modulation.AffineTail HBL.Modulation.Monopole HBL.TypeIIDynamicSelection.TerminalMassRigidity
open HBL.TypeIIDynamicSelection.QuadraticTypeII HBL.TypeIIDynamicSelection.QuadraticWeakLimit
open HBL.TypeIIDynamicSelection.QuadraticQuarticDerivative HBL.TypeIIDynamicSelection.QuadraticRadialPotentialL2
open HBL.TypeIIDynamicSelection.RadialWeakNonlinearity HBL.TypeIIDynamicSelection.QuadraticPhysicalPotential

private abbrev μ : Measure ℝ := volume.restrict (Ioi 0)
private def ρ (z : ℝ) := hartreeRadialLog 1 z / Real.sqrt z
private def ν : Measure ℝ := μ.withDensity (fun z => ‖ρ z‖ₑ)
private theorem ρ_meas : Measurable ρ := by unfold ρ hartreeRadialLog; fun_prop
private theorem ν_mass : ν univ = mellinMass := by
  unfold ν
  rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]
  rfl
private instance : IsFiniteMeasure ν := ⟨ν_mass ▸ mellinMass_lt_top⟩
private theorem ν_pos : ∀ᵐ z ∂ν, 0 < z := withDensity_absolutelyContinuous μ _ (ae_restrict_mem measurableSet_Ioi)

private def profile (g : ℝ → ℝ) (r z : ℝ) := Real.sqrt z * ((z*r)*g (z*r))
private abbrev C := 2*Real.pi*hartreeKappa

private theorem mellin (g : ℝ → ℝ) {r : ℝ} (hr : 0 < r) :
    radialHartreePotential g r = C * ∫ z, profile g r z ∂ν := by
  rw [ν,integral_withDensity_eq_integral_toReal_smul ρ_meas.enorm (Eventually.of_forall fun _ => by finiteness)]
  let f := fun y : ℝ => y*hartreeRadialLog r y*g y
  have he := integral_comp_mul_left_Ioi' f 0 hr
  simp only [smul_eq_mul,mul_zero] at he
  unfold radialHartreePotential
  change _ * (∫ y in Ioi (0:ℝ), f y) = _
  rw [← he,← mul_assoc,div_mul_cancel₀ _ hr.ne']
  congr 1
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioi (a:=(0:ℝ)))] with z hz
  change 0 < z at hz
  have hL : hartreeRadialLog r (r*z) = hartreeRadialLog 1 z := by
    unfold hartreeRadialLog
    rw [show r+r*z=r*(1+z) by ring,show r-r*z=r*(1-z) by ring,abs_mul,abs_of_pos hr,mul_div_mul_left _ _ hr.ne']
  have hp : 0 ≤ ρ z := div_nonneg (hartreeRadialLog_nonneg _ _ zero_lt_one hz) (Real.sqrt_nonneg _)
  dsimp only [f,profile,smul_eq_mul]
  rw [toReal_enorm,Real.norm_of_nonneg hp,ρ,← mul_assoc,div_mul_cancel₀ _ (Real.sqrt_pos.mpr hz).ne',hL,mul_comm r z]
  ring

private theorem field_meas (q : RayL2) : Measurable (rayField q) :=
  (continuous_primitive q).measurable.div Complex.continuous_ofReal.measurable
private theorem quartic_meas (q : RayL2) : Measurable (quartic q) := (field_meas q).norm.pow_const 4
private theorem euler_meas (q : RayL2) : Measurable (eulerQuartic q) :=
  (quartic_meas q).add (measurable_id.mul (measurable_deriv (quartic q)))

private theorem scalar_ac (q : RayL2) (L : ℂ →L[ℝ] ℝ) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    AbsolutelyContinuousOnInterval (fun y => L (rayField q y)) a b := by
  let f := fun y : ℝ => L (q y)
  let F := fun y : ℝ => ∫ t in (0:ℝ)..y, f t
  have hq (r t : ℝ) : IntervalIntegrable (fun y => q y) volume r t :=
    (((Lp.memLp q).locallyIntegrable (by norm_num)).integrableOn_isCompact isCompact_uIcc).intervalIntegrable
  have hf (r t : ℝ) : IntervalIntegrable f volume r t :=
    ⟨L.integrable_comp (hq r t).1,L.integrable_comp (hq r t).2⟩
  have hF : AbsolutelyContinuousOnInterval F a b :=
    ((hf 0 b).absolutelyContinuousOnInterval_intervalIntegral (c:=0) (by simp)).mono (by
      rw [uIcc_of_le hab,uIcc_of_le (ha.le.trans hab)]
      exact Icc_subset_Icc_left ha.le)
  have hi : ContDiffOn ℝ 1 (fun y : ℝ => y⁻¹) (uIcc a b) :=
    contDiffOn_id.inv (fun y hy => (ha.trans_le (uIcc_of_le hab ▸ hy).1).ne')
  apply (hF.fun_mul hi.absolutelyContinuousOnInterval).congr
  intro y hy
  have hp := ha.trans_le (uIcc_of_le hab ▸ hy).1
  have he : F y = L (energyPrimitive q y) := by
    change (∫ t in (0:ℝ)..y, f t) = _
    rw [show (∫ t in (0:ℝ)..y, f t) = L (∫ t in (0:ℝ)..y, q t) from L.intervalIntegral_comp_comm (hq _ _),
      intervalIntegral.integral_of_le hp.le,energyPrimitive]
  dsimp only
  rw [he,rayField,show energyPrimitive q y/(y:ℂ) = y⁻¹ • energyPrimitive q y by
    simp [Complex.real_smul,div_eq_mul_inv,mul_comm],map_smul,smul_eq_mul,mul_comm]

/-- The canonical complex-valued field is locally absolutely continuous away from the origin. -/
theorem rayField_locally_AC (q : RayL2) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    AbsolutelyContinuousOnInterval (rayField q) a b := by
  have hR := Complex.ofRealCLM.lipschitzWith.comp_absolutelyContinuousOnInterval (scalar_ac q Complex.reCLM ha hab)
  have hI := Complex.ofRealCLM.lipschitzWith.comp_absolutelyContinuousOnInterval (scalar_ac q Complex.imCLM ha hab)
  apply (hR.fun_add (hI.const_smul Complex.I)).congr
  intro y _
  change ((rayField q y).re : ℂ) + Complex.I * ((rayField q y).im : ℂ) = rayField q y
  rw [mul_comm,Complex.re_add_im]

private theorem quartic_ac (q : RayL2) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    AbsolutelyContinuousOnInterval (quartic q) a b := by
  have hR := scalar_ac q Complex.reCLM ha hab
  have hI := scalar_ac q Complex.imCLM ha hab
  have hs := (hR.fun_mul hR).fun_add (hI.fun_mul hI)
  apply (hs.fun_mul hs).congr
  intro y _
  change (_+_)*(_+_) = ‖rayField q y‖^4
  rw [show ‖rayField q y‖^4 = (‖rayField q y‖^2)^2 by ring,Complex.sq_norm]
  simp only [Complex.normSq_apply,Complex.reCLM_apply,Complex.imCLM_apply,sq]

private theorem slice_FTC (q : RayL2) {a b z : ℝ} (ha : 0 < a) (hab : a ≤ b) (hz : 0 < z) :
    (∫ r in a..b, profile (eulerQuartic q) r z / r) =
      profile (quartic q) b z - profile (quartic q) a z := by
  have hza := mul_pos hz ha
  have hzab := mul_le_mul_of_nonneg_left hab hz.le
  have hf := quartic_ac q hza hzab
  have hv := contDiffOn_id.absolutelyContinuousOnInterval.fun_mul hf
  have hd : (∫ y in z*a..z*b, eulerQuartic q y) = (z*b)*quartic q (z*b) - (z*a)*quartic q (z*a) := by
    apply Eq.trans _ hv.integral_deriv_eq_sub
    apply intervalIntegral.integral_congr_ae
    filter_upwards [hf.ae_differentiableAt] with y h hy
    have h' := (hasDerivAt_id y).mul (h (uIoc_subset_uIcc hy)).hasDerivAt
    change eulerQuartic q y = deriv (id * quartic q) y
    simpa only [id_eq,one_mul,eulerQuartic] using h'.deriv.symm
  have hc := intervalIntegral.mul_integral_comp_mul_left (a:=a) (b:=b) (f:=eulerQuartic q) z
  calc
    _ = ∫ r in a..b, Real.sqrt z * (z*eulerQuartic q (z*r)) := by
      apply intervalIntegral.integral_congr_ae
      apply Eventually.of_forall
      intro r hr
      rw [uIoc_of_le hab] at hr
      have hpos := ha.trans hr.1
      unfold profile
      field_simp
    _ = _ := by rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,hc,hd]; unfold profile; ring

private theorem profile_meas (g : ℝ → ℝ) (hg : Measurable g) : Measurable (Function.uncurry (profile g)) := by
  have h : Measurable (fun p : ℝ × ℝ => g (p.2*p.1)) := hg.comp (measurable_snd.mul measurable_fst)
  unfold profile Function.uncurry
  fun_prop

private theorem profile_deriv_integrable (q : RayL2) {M U a b : ℝ} (hM : 0 < M) (hU : 0 < U)
    (hq : ‖q‖ ≤ M) (hu : ∀ r : ℝ, 0 < r → ‖rayField q r‖ ≤ U) (ha : 0 < a) :
    Integrable (Function.uncurry (fun r z => profile (eulerQuartic q) r z / r))
      ((volume.restrict (Ioc a b)).prod ν) := by
  let η := volume.restrict (Ioc a b)
  let w := fun y : ℝ => y * eulerQuartic q y
  let F := Function.uncurry (profile (eulerQuartic q))
  have hF : Measurable F := profile_meas _ (euler_meas q)
  have hw : IntegrableOn (fun y => (w y)^2) (Ioi 0) := (quartic_euler_L2_polar hM hU hq hu).1
  have hwin : (∫⁻ y, ‖w y‖ₑ^2 ∂μ) < ⊤ := by
    have h := hw.hasFiniteIntegral
    change (∫⁻ y, ‖(w y)^2‖ₑ ∂μ) < ⊤ at h
    simpa only [sq,enorm_mul] using h
  have hi : (∫⁻ p, ‖F p‖ₑ^2 ∂η.prod ν) < ⊤ := by
    rw [lintegral_prod_symm _ (hF.enorm.pow_const 2).aemeasurable]
    calc
      _ ≤ ∫⁻ _ : ℝ, (∫⁻ y, ‖w y‖ₑ^2 ∂μ) ∂ν := by
        apply lintegral_mono_ae
        filter_upwards [ν_pos] with z hz
        rw [← weighted_dilation_sq w hw hz]
        dsimp only [η,μ,F,Function.uncurry,profile,w]
        simp only [enorm_mul]
        apply lintegral_mono_set
        exact fun r hr => ha.trans hr.1
      _ < ⊤ := by rw [lintegral_const]; exact ENNReal.mul_lt_top hwin (measure_lt_top _ _)
  have hF2 : MemLp F 2 (η.prod ν) := by
    apply (memLp_two_iff_integrable_sq hF.aestronglyMeasurable).mpr
    refine ⟨(hF.pow_const 2).aestronglyMeasurable,?_⟩
    change (∫⁻ p, ‖(F p)^2‖ₑ ∂η.prod ν) < ⊤
    simpa only [sq,enorm_mul] using hi
  have hfinite : IsFiniteMeasure η := by dsimp [η]; infer_instance
  have hR : ∀ᵐ p : ℝ × ℝ ∂η.prod ν, a < p.1 := by
    apply (Measure.ae_prod_iff_ae_ae (measurable_fst measurableSet_Ioi)).mpr
    filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioc (a:=a) (b:=b))] with r hr
    exact Eventually.of_forall fun _ => hr.1
  apply ((hF2.integrable (by norm_num)).norm.const_mul a⁻¹).mono' (hF.div measurable_fst).aestronglyMeasurable
  filter_upwards [hR] with p hp
  change ‖F p/p.1‖ ≤ a⁻¹*‖F p‖
  rw [norm_div,Real.norm_of_nonneg (ha.trans hp).le,div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_right (inv_anti₀ ha hp.le) (norm_nonneg _)

private theorem endpoint_integrable (q : RayL2) {M U r : ℝ} (hM : 0 < M) (hU : 0 < U)
    (hq : ‖q‖ ≤ M) (hu : ∀ r : ℝ, 0 < r → ‖rayField q r‖ ≤ U) (hr : 0 < r) :
    Integrable (profile (quartic q) r) ν := by
  have hf : Measurable (profile (quartic q) r) :=
    (profile_meas _ (quartic_meas q)).comp (measurable_const.prodMk measurable_id)
  apply (integrable_const (r*U^4+M^4/r)).mono' hf.aestronglyMeasurable
  filter_upwards [ν_pos] with z hz
  have hy := mul_pos hz hr
  change ‖Real.sqrt z * ((z*r)*‖rayField q (z*r)‖^4)‖ ≤ _
  rw [Real.norm_of_nonneg (by positivity)]
  by_cases h : z ≤ 1
  · apply le_add_of_le_of_nonneg _ (by positivity)
    have hs : Real.sqrt z ≤ 1 := Real.sqrt_le_iff.mpr ⟨zero_le_one,by simpa only [one_pow] using h⟩
    have hx := pow_le_pow_left₀ (norm_nonneg _) (hu _ hy) 4
    exact (mul_le_mul (show Real.sqrt z ≤ 1 from hs) (mul_le_mul
      (show z*r ≤ r by simpa using mul_le_mul_of_nonneg_right h hr.le) hx (by positivity) hr.le)
      (by positivity) zero_le_one).trans_eq (one_mul _)
  · apply le_add_of_nonneg_of_le (by positivity)
    have hsz : Real.sqrt z ≤ z := Real.sqrt_le_iff.mpr ⟨hz.le,by nlinarith [show 1 ≤ z from le_of_not_ge h]⟩
    apply (le_div_iff₀ hr).mpr
    have he := pow_le_pow_left₀ (by positivity) (field_sq_bound hq hy) 2
    nlinarith only [he,mul_le_mul_of_nonneg_right hsz (by positivity : 0 ≤ (z*r)*‖rayField q (z*r)‖^4*r)]

private theorem ratio (q : RayL2) {r : ℝ} (hr : 0 < r) :
    radialHartreePotential (eulerQuartic q) r / r =
      C * ∫ z, profile (eulerQuartic q) r z / r ∂ν := by
  rw [mellin _ hr,integral_div]
  ring

/-- The full untruncated potential has the indicated increments on every compact positive
interval, with absolute integrability of the derivative. -/
theorem potential_euler_interval {q : RayL2} {M U a b : ℝ} (hM : 0 < M) (hU : 0 < U)
    (hq : ‖q‖ ≤ M) (hu : ∀ r : ℝ, 0 < r → ‖rayField q r‖ ≤ U) (ha : 0 < a) (hab : a ≤ b) :
    IntervalIntegrable (fun r => radialHartreePotential (eulerQuartic q) r / r) volume a b ∧
      (∫ r in a..b, radialHartreePotential (eulerQuartic q) r / r) =
        radialHartreePotential (quartic q) b - radialHartreePotential (quartic q) a := by
  have hi := profile_deriv_integrable (b:=b) q hM hU hq hu ha
  constructor
  · rw [intervalIntegrable_iff,uIoc_of_le hab]
    refine (hi.integral_prod_left.const_mul C).congr ?_
    filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioc (a:=a) (b:=b))] with r hr
    exact (ratio q (ha.trans hr.1)).symm
  calc
    _ = ∫ r in a..b, C * ∫ z, profile (eulerQuartic q) r z / r ∂ν := by
      apply intervalIntegral.integral_congr_ae
      apply Eventually.of_forall
      intro r hr
      rw [uIoc_of_le hab] at hr
      exact ratio q (ha.trans hr.1)
    _ = C * ∫ z, (∫ r in a..b, profile (eulerQuartic q) r z / r) ∂ν := by
      rw [intervalIntegral.integral_const_mul,intervalIntegral_integral_swap (by simpa only [uIoc_of_le hab] using hi)]
    _ = _ := by
      rw [integral_congr_ae (ν_pos.mono fun z hz => slice_FTC q ha hab hz),
        integral_sub (endpoint_integrable q hM hU hq hu (ha.trans_le hab)) (endpoint_integrable q hM hU hq hu ha),
        mellin _ (ha.trans_le hab),mellin _ ha,mul_sub]

/-- For all compact positive intervals, the locally absolutely continuous representative
is the actual radial integral at every point of that interval. -/
theorem potential_locally_AC {q : RayL2} {M U a b : ℝ} (hM : 0 < M) (hU : 0 < U)
    (hq : ‖q‖ ≤ M) (hu : ∀ r : ℝ, 0 < r → ‖rayField q r‖ ≤ U) (ha : 0 < a) (hab : a ≤ b) :
    AbsolutelyContinuousOnInterval (radialHartreePotential (quartic q)) a b := by
  have hi := (potential_euler_interval hM hU hq hu ha hab).1
  have hprim := hi.absolutelyContinuousOnInterval_intervalIntegral (c:=a) (by simp)
  have hc : AbsolutelyContinuousOnInterval (fun _ : ℝ => radialHartreePotential (quartic q) a) a b :=
    contDiffOn_const.absolutelyContinuousOnInterval
  apply (hprim.fun_add hc).congr
  intro y hy
  rw [uIcc_of_le hab] at hy
  dsimp only
  rw [(potential_euler_interval hM hU hq hu ha hy.1).2,sub_add_cancel]

/-- Distributional identification on the positive ray. Test functions may be any
absolutely continuous functions vanishing at the interval endpoints. -/
theorem quartic_potential_weak_derivative {q : RayL2} {M U a b : ℝ} (hM : 0 < M) (hU : 0 < U)
    (hq : ‖q‖ ≤ M) (hu : ∀ r : ℝ, 0 < r → ‖rayField q r‖ ≤ U) (ha : 0 < a) (hab : a ≤ b)
    (φ : ℝ → ℝ) (hφ : AbsolutelyContinuousOnInterval φ a b) (hφa : φ a = 0) (hφb : φ b = 0) :
    (∫ r in a..b, radialHartreePotential (quartic q) r * deriv φ r) =
      - ∫ r in a..b, (radialHartreePotential (eulerQuartic q) r / r) * φ r := by
  have hi := (potential_euler_interval hM hU hq hu ha hab).1
  have hAC := potential_locally_AC hM hU hq hu ha hab
  rw [hAC.integral_mul_deriv_eq_deriv_mul hφ,hφb,hφa,mul_zero,mul_zero,sub_zero,zero_sub]
  congr 1
  apply intervalIntegral.integral_congr_ae
  filter_upwards [hi.ae_hasDerivAt_integral,Measure.ae_ne volume b] with r hr hrb hmem
  rw [uIoc_of_le hab] at hmem
  have hr' : r ∈ Ioo a b := ⟨hmem.1,lt_of_le_of_ne hmem.2 hrb⟩
  have h := (hr (uIcc_of_le hab ▸ ⟨hmem.1.le,hmem.2⟩) a (by simp)).add_const (radialHartreePotential (quartic q) a)
  have hp : HasDerivAt (radialHartreePotential (quartic q)) (radialHartreePotential (eulerQuartic q) r / r) r := by
    apply h.congr_of_eventuallyEq
    filter_upwards [isOpen_Ioo.mem_nhds hr'] with s hs
    rw [(potential_euler_interval hM hU hq hu ha hs.1.le).2,sub_add_cancel]
  rw [hp.deriv]

#print axioms potential_euler_interval
#print axioms potential_locally_AC
#print axioms quartic_potential_weak_derivative
end HBL.TypeIIDynamicSelection.QuadraticPotentialWeakDerivative
