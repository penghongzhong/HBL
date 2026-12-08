import HBL.TypeIIDynamicSelection.QuadraticRadialHardy
import HBL.TypeIIDynamicSelection.QuadraticPhysicalPotential
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.Analysis.InnerProductSpace.Calculus

/-! Euler derivative of the actual quartic density of an arbitrary energy slice. -/
noncomputable section
open Set MeasureTheory Filter
open scoped ENNReal Topology InnerProductSpace
namespace HBL.TypeIIDynamicSelection.QuadraticQuarticDerivative
open HBL.Modulation.AffineTail HBL.Modulation.Monopole HBL.TypeIIDynamicSelection.TerminalMassRigidity
open HBL.TypeIIDynamicSelection.QuadraticTypeII HBL.TypeIIDynamicSelection.QuadraticWeakLimit
open HBL.TypeIIDynamicSelection.QuadraticRadialHardy HBL.TypeIIDynamicSelection.QuadraticPhysicalPotential
open HBL.TypeIIDynamicSelection.QuadraticRadialPotentialL2

private abbrev μ : Measure ℝ := volume.restrict (Ioi 0)
def fieldGradient (q : RayL2) (r : ℝ) := (q r - rayField q r)/(r:ℂ)
def quartic (q : RayL2) (r : ℝ) := ‖rayField q r‖^4
def eulerQuartic (q : RayL2) (r : ℝ) := quartic q r + r*deriv (quartic q) r

theorem ae_hasDerivAt_rayField (q : RayL2) :
    ∀ᵐ r ∂μ, HasDerivAt (rayField q) (fieldGradient q r) r := by
  have h := LocallyIntegrable.ae_hasDerivAt_integral ((Lp.memLp q).locallyIntegrable (by norm_num))
  filter_upwards [ae_restrict_of_ae (s:=Ioi (0:ℝ)) h,
    ae_restrict_mem (μ:=volume) (measurableSet_Ioi (a:=(0:ℝ)))] with r h hr
  change 0 < r at hr
  have hp : HasDerivAt (energyPrimitive q) (q r) r :=
    (h 0).congr_of_eventuallyEq (by
      filter_upwards [Ioi_mem_nhds hr] with y hy
      exact (intervalIntegral.integral_of_le (show 0 ≤ y from hy.le)).symm)
  have hs := (hasDerivAt_inv hr.ne').smul hp
  convert hs using 1
  · ext y
    simp [rayField,Complex.real_smul,div_eq_mul_inv,mul_comm]
  · simp only [fieldGradient,rayField,Complex.real_smul,Complex.ofReal_inv,Complex.ofReal_neg,
      Complex.ofReal_pow]
    field_simp [hr.ne']
    ring

private theorem derivative_bound {q : RayL2} {r : ℝ}
    (h : HasDerivAt (rayField q) (fieldGradient q r) r) :
    |deriv (quartic q) r| ≤ 4*‖rayField q r‖^3*‖fieldGradient q r‖ := by
  have hq : HasDerivAt (fun y => (‖rayField q y‖^2)^2) _ r := h.norm_sq.pow 2
  have hid : quartic q = fun y => (‖rayField q y‖^2)^2 := by
    ext y
    unfold quartic
    ring
  rw [hid,hq.deriv]
  simp only [Nat.cast_ofNat,Nat.add_one_sub_one,pow_one,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2),abs_of_nonneg (sq_nonneg ‖rayField q r‖)]
  have hi := abs_real_inner_le_norm (rayField q r) (fieldGradient q r)
  nlinarith only [mul_le_mul_of_nonneg_left hi (by positivity : 0 ≤ 4*‖rayField q r‖^2)]

theorem ae_quartic_derivative_bound {q : RayL2} {M U : ℝ} (hq : ‖q‖ ≤ M)
    (hu : ∀ r : ℝ, 0 < r → ‖rayField q r‖ ≤ U) :
    ∀ᵐ r ∂μ, |r * deriv (quartic q) r| ≤ 4*M^2*U*‖fieldGradient q r‖ := by
  filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioi (a:=(0:ℝ))),ae_hasDerivAt_rayField q] with r hr h
  change 0 < r at hr
  rw [abs_mul,abs_of_pos hr]
  calc
    _ ≤ r*(4*‖rayField q r‖^3*‖fieldGradient q r‖) := mul_le_mul_of_nonneg_left (derivative_bound h) hr.le
    _ = 4*((r*‖rayField q r‖^2)*‖rayField q r‖)*‖fieldGradient q r‖ := by ring
    _ ≤ _ := by
      have h1 := mul_le_mul (field_sq_bound hq hr) (hu r hr) (norm_nonneg _) (sq_nonneg _)
      nlinarith only [mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ 4*‖fieldGradient q r‖)]

private theorem field_meas (q : RayL2) : Measurable (rayField q) :=
  (continuous_primitive q).measurable.div Complex.continuous_ofReal.measurable
private theorem quartic_meas (q : RayL2) : Measurable (quartic q) := (field_meas q).norm.pow_const 4
private theorem euler_meas (q : RayL2) : Measurable (eulerQuartic q) :=
  (quartic_meas q).add (measurable_id.mul (measurable_deriv (quartic q)))

private def gradientEnergy (q : RayL2) (r : ℝ) := r^2 * ‖fieldGradient q r‖^2
private theorem gradient_meas (q : RayL2) : Measurable (fieldGradient q) :=
  ((Lp.stronglyMeasurable q).measurable.sub (field_meas q)).div Complex.continuous_ofReal.measurable

private theorem physical_integral (q : RayL2) :
    IntegrableOn (gradientEnergy q) (Ioi (0:ℝ)) ∧
      (∫ r in Ioi (0:ℝ), gradientEnergy q r) ≤ 10*‖q‖^2 := by
  have h : (∫⁻ r, ENNReal.ofReal (gradientEnergy q r) ∂μ) ≤ ENNReal.ofReal (10*‖q‖^2) := by
    simp only [gradientEnergy,ENNReal.ofReal_mul (sq_nonneg _),ENNReal.ofReal_pow (norm_nonneg _),
      ofReal_norm,ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 10),ENNReal.ofReal_ofNat]
    exact physical_gradient_energy q
  have hn (r : ℝ) : 0 ≤ gradientEnergy q r := mul_nonneg (sq_nonneg _) (sq_nonneg _)
  have hi : IntegrableOn (gradientEnergy q) (Ioi 0) := by
    constructor
    · exact ((measurable_id.pow_const 2).mul ((gradient_meas q).norm.pow_const 2)).aestronglyMeasurable
    · change (∫⁻ r, ‖gradientEnergy q r‖ₑ ∂μ) < ⊤
      simp_rw [← ofReal_norm,Real.norm_of_nonneg (hn _)]
      exact h.trans_lt ENNReal.ofReal_lt_top
  refine ⟨hi,?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall hn)] at h
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h

/-- The genuine differentiable-a.e. Euler source f+y f', for f=|u|^4,
is square-integrable with polar measure y²dy, uniformly in the slice. -/
theorem quartic_euler_L2_polar {q : RayL2} {M U : ℝ} (hM : 0 < M) (hU : 0 < U)
    (hq : ‖q‖ ≤ M) (hu : ∀ r : ℝ, 0 < r → ‖rayField q r‖ ≤ U) :
    IntegrableOn (fun r => (r*eulerQuartic q r)^2) (Ioi (0:ℝ)) ∧
      (∫ r in Ioi (0:ℝ), (r*eulerQuartic q r)^2) ≤ 323*M^6*U^2 := by
  obtain ⟨hf,hfv⟩ := quartic_density_L2_polar hM hU hq hu
  obtain ⟨hd,hdv⟩ := physical_integral q
  let c := 32*M^4*U^2
  let g (r : ℝ) := 2*(r^2*‖rayField q r‖^8) + c * gradientEnergy q r
  have hg : IntegrableOn g (Ioi 0) := (hf.const_mul 2).add (hd.const_mul c)
  have ha : ∀ᵐ r ∂μ, (r*eulerQuartic q r)^2 ≤ g r := by
    filter_upwards [ae_quartic_derivative_bound hq hu] with r hr
    have h1 := pow_le_pow_left₀ (abs_nonneg _) hr 2
    rw [sq_abs] at h1
    have h2 : ((quartic q r) + r*deriv (quartic q) r)^2 ≤ 2*((quartic q r)^2 + (r*deriv (quartic q) r)^2) := by
      nlinarith only [sq_nonneg ((quartic q r) - r*deriv (quartic q) r)]
    rw [mul_pow]
    dsimp [g,c,gradientEnergy,eulerQuartic,quartic] at *
    nlinarith only [mul_le_mul_of_nonneg_left h2 (sq_nonneg r),
      mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 2*r^2)]
  have hi : IntegrableOn (fun r => (r*eulerQuartic q r)^2) (Ioi 0) := by
    apply hg.mono' ((measurable_id.mul (euler_meas q)).pow_const 2).aestronglyMeasurable
    filter_upwards [ha] with r hr
    change ‖(r*eulerQuartic q r)^2‖ ≤ g r
    rwa [Real.norm_of_nonneg (sq_nonneg _)]
  refine ⟨hi,(integral_mono_ae hi hg ha).trans ?_⟩
  dsimp only [g]
  rw [integral_add (hf.const_mul 2) (hd.const_mul c),integral_const_mul,integral_const_mul]
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have h1 := mul_le_mul_of_nonneg_left (hdv.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) hq 2) (by norm_num))) hc
  dsimp [c] at *
  nlinarith only [h1,hfv,mul_nonneg (by positivity : 0 ≤ M^6) (sq_nonneg U)]

/-- The corresponding untruncated physical potential is in unweighted L²(dr). -/
theorem full_euler_potential_L2 {q : RayL2} {M U : ℝ} (hM : 0 < M) (hU : 0 < U)
    (hq : ‖q‖ ≤ M) (hu : ∀ r : ℝ, 0 < r → ‖rayField q r‖ ≤ U) :
    (∫⁻ r in Ioi (0:ℝ), ‖radialHartreePotential (eulerQuartic q) r‖ₑ^2) ≤
      ‖2*Real.pi*hartreeKappa‖ₑ^2 * mellinMass^2 * ENNReal.ofReal (323*M^6*U^2) := by
  obtain ⟨hi,hval⟩ := quartic_euler_L2_polar hM hU hq hu
  apply (radial_potential_L2 (eulerQuartic q) (euler_meas q) hi).trans
  apply mul_le_mul_right
  have hh (r : ℝ) : ‖r*eulerQuartic q r‖ₑ^2 = ENNReal.ofReal ((r*eulerQuartic q r)^2) := by
    rw [← sq_abs (r*eulerQuartic q r),ENNReal.ofReal_pow (abs_nonneg _) 2,← Real.norm_eq_abs,ofReal_norm]
  simp_rw [hh]
  rw [← ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall fun _ => sq_nonneg _)]
  exact ENNReal.ofReal_le_ofReal hval

#print axioms ae_hasDerivAt_rayField
#print axioms ae_quartic_derivative_bound
#print axioms quartic_euler_L2_polar
#print axioms full_euler_potential_L2
end HBL.TypeIIDynamicSelection.QuadraticQuarticDerivative
