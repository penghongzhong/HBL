import HBL.TypeIIDynamicSelection.QuadraticPhysicalForcing

/-! The true nonlinear source in the evolution of the radial energy
coordinate q=(ru)'. All bounds are for its actual spatial derivative. -/
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace HBL.TypeIIDynamicSelection.QuadraticEnergyForcing
open HBL.Modulation.Monopole HBL.Modulation.AffineTail
open HBL.TypeIIDynamicSelection.TerminalMassRigidity HBL.TypeIIDynamicSelection.QuadraticTypeII
open HBL.TypeIIDynamicSelection.QuadraticPhysicalForcing HBL.TypeIIDynamicSelection.QuadraticRadialHardy
open HBL.TypeIIDynamicSelection.QuadraticQuarticDerivative HBL.TypeIIDynamicSelection.QuadraticPhysicalPotential
open HBL.TypeIIDynamicSelection.RadialWeakNonlinearity HBL.TypeIIDynamicSelection.QuadraticWeakLimit

private abbrev μ : Measure ℝ := volume.restrict (Ioi 0)
private def K := |2*Real.pi*hartreeKappa| * (2*rowMass+8)
def coordConstantSq := 8*K^2+2*forcingConstantSq

private theorem u_sq (q : RayL2) :
    IntegrableOn (fun r => ‖rayField q r‖^2) (Ioi 0) ∧
      (∫ r in Ioi (0:ℝ), ‖rayField q r‖^2) ≤ 4*‖q‖^2 := by
  have m : Measurable (rayField q) := (continuous_primitive q).measurable.div Complex.continuous_ofReal.measurable
  apply real_L2 m.norm (by positivity)
  simp only [enorm_norm,ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 4),ENNReal.ofReal_ofNat,
    ENNReal.ofReal_pow (norm_nonneg _),ofReal_norm]
  exact (rayField_hardy q).trans (mul_le_mul_right ((setLIntegral_le_lintegral _ _).trans_eq (total_energy q)) _)

def coordSource (q : RayL2) (r : ℝ) :=
  deriv (fun y : ℝ => y • complexRadialHartreeNonlinearity (rayField q) y) r

/-- Spatial derivative of rN for almost every radius. -/
theorem ae_coordinate_source {q : RayL2} {M U : ℝ} (hM : 0 < M) (hU : 0 < U)
    (hq : ‖q‖ ≤ M) (hu : ∀ r : ℝ, 0 < r → ‖rayField q r‖ ≤ U) :
    ∀ᵐ r ∂μ, coordSource q r = complexRadialHartreeNonlinearity (rayField q) r+
      r • deriv (complexRadialHartreeNonlinearity (rayField q)) r := by
  filter_upwards [ae_force_differentiable hM hU hq hu] with r hr
  have h : HasDerivAt (fun y : ℝ => y • complexRadialHartreeNonlinearity (rayField q) y)
      (r • deriv (complexRadialHartreeNonlinearity (rayField q)) r+(1:ℝ) • complexRadialHartreeNonlinearity (rayField q) r) r :=
    (hasDerivAt_id r).smul hr.hasDerivAt
  rw [coordSource,h.deriv,one_smul,add_comm]

theorem physical_coordinate_source_L2 {q : RayL2} {M U : ℝ} (hM : 0 < M) (hU : 0 < U)
    (hq : ‖q‖ ≤ M) (hu : ∀ r : ℝ, 0 < r → ‖rayField q r‖ ≤ U) :
    IntegrableOn (fun r => ‖coordSource q r‖^2) (Ioi 0) ∧
    (∫ r in Ioi (0:ℝ), ‖coordSource q r‖^2) ≤ coordConstantSq*M^6*U^8 := by
  let A := K*M^2*U^4
  have kpos : 0 ≤ K := by unfold K; exact mul_nonneg (abs_nonneg _) (by linarith [rowMass_nonneg])
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hforce (r : ℝ) (hr : 0 < r) :
      ‖complexRadialHartreeNonlinearity (rayField q) r‖ ≤ A*‖rayField q r‖ := by
    let u := rayField q r
    have hp := full_potential_sup_bound hM hU hq hu hr
    change |_| ≤ K*M^2*U^2 at hp
    unfold complexRadialHartreeNonlinearity
    simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_pow,abs_norm]
    dsimp [A]
    nlinarith only [mul_le_mul_of_nonneg_right (mul_le_mul hp
      (pow_le_pow_left₀ (norm_nonneg _) (hu r hr) 2) (sq_nonneg _) (by positivity)) (norm_nonneg (rayField q r))]
  obtain ⟨iu,bu⟩ := u_sq q
  obtain ⟨ig,bg⟩ := physical_forcing_gradient_L2 hM hU hq hu
  let B := fun r : ℝ => (2*A^2)*‖rayField q r‖^2+2*forcingEnergy q r
  have iB : Integrable B μ := (iu.const_mul (2*A^2)).add (ig.const_mul 2)
  have major : ∀ᵐ r ∂μ, ‖coordSource q r‖^2 ≤ B r := by
    filter_upwards [ae_coordinate_source hM hU hq hu,ae_restrict_mem (μ:=volume)
      (measurableSet_Ioi (a:=(0:ℝ)))] with r he hr
    have hr0 : 0 < r := hr
    rw [he]
    apply (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le ..) 2).trans
    rw [norm_smul,Real.norm_of_nonneg hr0.le]
    dsimp only [B,forcingEnergy]
    have h := pow_le_pow_left₀ (norm_nonneg _) (hforce r hr0) 2
    nlinarith only [h,sq_nonneg (‖complexRadialHartreeNonlinearity (rayField q) r‖-
      r*‖deriv (complexRadialHartreeNonlinearity (rayField q)) r‖)]
  have mg : Measurable (coordSource q) := measurable_deriv _
  have hi : IntegrableOn (fun r => ‖coordSource q r‖^2) (Ioi 0) := iB.mono'
    (mg.norm.pow_const 2).aestronglyMeasurable (by simpa only [Real.norm_of_nonneg (sq_nonneg _)] using major)
  refine ⟨hi,(integral_mono_ae hi iB major).trans ?_⟩
  dsimp only [B]
  rw [integral_add (iu.const_mul (2*A^2)) (ig.const_mul 2),integral_const_mul,integral_const_mul]
  have hh := bu.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hq 2) (by norm_num : (0:ℝ) ≤ 4))
  have h₁ := mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ 2*A^2)
  dsimp [A] at h₁ ⊢
  unfold coordConstantSq
  nlinarith only [h₁,bg]

#print axioms ae_coordinate_source
#print axioms physical_coordinate_source_L2
end HBL.TypeIIDynamicSelection.QuadraticEnergyForcing
