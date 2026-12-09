import HBL.TypeIIDynamicSelection.QuadraticEnergyForcing
import HBL.TypeIIDynamicSelection.HartreeBackgroundSchur
import HBL.TypeIIDynamicSelection.QuadraticRadiationCoordinate

/-! Uniform control of the actual two-radius Hartree kernel by critical radial
energy. The simultaneous majorant permits arbitrary test and perturbation
directions in the energy space. -/
noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal InnerProductSpace

namespace HBL.TypeIIDynamicSelection.CriticalHartreeEnvelope
open TerminalMassRigidity QuadraticTypeII QuadraticWeakLimit QuadraticRadialHardy
open QuadraticPhysicalForcing QuadraticPhysicalPotential QuadraticRadiationCoordinate
open HartreeBackgroundSchur RadialHartreePotentialEnergy RadialWeakNonlinearity

theorem field_meas (a : RayL2) : Measurable (rayField a) :=
  (continuous_primitive a).measurable.div Complex.continuous_ofReal.measurable

private theorem square_mass (q : RayL2) :
    Integrable (fun r => ‖rayField q r‖^2) rayMeasure ∧
    (∫ r, ‖rayField q r‖^2 ∂rayMeasure) ≤ 4*‖q‖^2 := by
  apply real_L2 (field_meas q).norm (by positivity)
  simp only [enorm_norm,ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤4),ENNReal.ofReal_ofNat,
    ENNReal.ofReal_pow (norm_nonneg _),ofReal_norm]
  exact (rayField_hardy q).trans (mul_le_mul_right ((setLIntegral_le_lintegral _ _).trans_eq (total_energy q)) _)

def cover (a b c : RayL2) (r : ℝ) := ‖rayField a r‖+‖rayField b r‖+‖rayField c r‖

def cost (M : ℝ) := schurConstant*((9*M^2)^3*(36*M^2))

theorem cost_nonneg (M : ℝ) : 0≤cost M := by
  have hs : 0≤schurConstant := mul_nonneg (abs_nonneg _) rowMass_nonneg
  unfold cost
  positivity

theorem cover_bounds (a b c : RayL2) (r : ℝ) :
    ‖rayField a r‖≤cover a b c r ∧ ‖rayField b r‖≤cover a b c r ∧
    ‖rayField c r‖≤cover a b c r := by
  unfold cover
  constructor
  · linarith [norm_nonneg (rayField b r),norm_nonneg (rayField c r)]
  constructor
  · linarith [norm_nonneg (rayField a r),norm_nonneg (rayField c r)]
  · linarith [norm_nonneg (rayField a r),norm_nonneg (rayField b r)]

/-- A single envelope dominates all eight slots even when the three supplied
fields are different. The bound is uniform over Galerkin ranks and scales. -/
theorem kernel_cover {a b c : RayL2} {M : ℝ} (ha : ‖a‖≤M) (hb : ‖b‖≤M) (hc : ‖c‖≤M) :
    Integrable (envelope (cover a b c)) (rayMeasure.prod rayMeasure) ∧
    (∫ z, envelope (cover a b c) z ∂rayMeasure.prod rayMeasure) ≤ cost M := by
  let E := cover a b c
  let Q := fun r => ‖rayField a r‖^2+‖rayField b r‖^2+‖rayField c r‖^2
  have three (x y z : ℝ) : (x+y+z)^2≤3*(x^2+y^2+z^2) := by
    nlinarith only [sq_nonneg (x-y),sq_nonneg (y-z),sq_nonneg (x-z)]
  have mE : Measurable E := ((field_meas a).norm.add (field_meas b).norm).add (field_meas c).norm
  have point (r : ℝ) : E r^2≤3*Q r := three _ _ _
  have ia := square_mass a
  have ib := square_mass b
  have ic := square_mass c
  have iQ : Integrable Q rayMeasure := (ia.1.add ib.1).add ic.1
  have iE : Integrable (fun r => E r^2) rayMeasure :=
    (iQ.const_mul 3).mono' (mE.pow_const 2).aestronglyMeasurable
      (Eventually.of_forall fun r => (Real.norm_of_nonneg (sq_nonneg _)).trans_le (point r))
  have sumint : (∫ r, Q r ∂rayMeasure) ≤ 12*M^2 := by
    unfold Q
    have iab : Integrable (fun r => ‖rayField a r‖^2+‖rayField b r‖^2) rayMeasure := ia.1.add ib.1
    rw [integral_add iab ic.1,integral_add ia.1 ib.1]
    linarith only [ia.2,ib.2,ic.2,pow_le_pow_left₀ (norm_nonneg _) ha 2,
      pow_le_pow_left₀ (norm_nonneg _) hb 2,pow_le_pow_left₀ (norm_nonneg _) hc 2]
  have loc : (∫ r, E r^2 ∂rayMeasure)≤36*M^2 := by
    have H := integral_mono iE (iQ.const_mul 3) point
    rw [integral_const_mul] at H
    linarith only [sumint,H]
  have rad (r : ℝ) (hr : 0<r) : r*E r^2≤9*M^2 := by
    have H := mul_le_mul_of_nonneg_left (point r) hr.le
    dsimp only [Q] at H
    nlinarith only [H,field_sq_bound ha hr,field_sq_bound hb hr,field_sq_bound hc hr]
  have pos : ∀ᵐ r : ℝ ∂rayMeasure, 0<r := ae_restrict_mem measurableSet_Ioi
  have high (r : ℝ) (hr : 0<r) : r^3*E r^8≤(9*M^2)^3*(E r^2) := by
    calc
      _ = (r*E r^2)^3*(E r^2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) (rad r hr) 3) (sq_nonneg _)
  have i8 : Integrable (fun r => r^3*E r^8) rayMeasure := by
    apply (iE.const_mul ((9*M^2)^3)).mono' (by fun_prop)
    filter_upwards [pos] with r hr
    rw [Real.norm_of_nonneg (by positivity : 0≤r^3*E r^8)]
    exact high r hr
  have int8 := integral_mono_ae i8 (iE.const_mul ((9*M^2)^3)) (pos.mono high)
  rw [integral_const_mul] at int8
  have h := schur_envelope mE i8
  have hs : 0≤schurConstant := mul_nonneg (abs_nonneg _) rowMass_nonneg
  exact ⟨h.1,h.2.trans (mul_le_mul_of_nonneg_left
    (int8.trans (mul_le_mul_of_nonneg_left loc (by positivity))) hs)⟩

def direction (q : RayL2) : RayL2 := (‖q‖⁻¹ : ℝ) • q

theorem direction_norm (q : RayL2) : ‖direction q‖≤1 := by
  by_cases hq : q=0
  · simp [hq,direction]
  · simp [direction,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),norm_ne_zero_iff.mpr hq]

theorem field_smul (c : ℝ) (q : RayL2) : rayField (c • q) = fun r => c • rayField q r := by
  funext r
  simp only [rayField,primitive_real_smul,Complex.real_smul,mul_div_assoc]

theorem field_direction (q : RayL2) :
    rayField q = fun r => ‖q‖ • rayField (direction q) r := by
  have h : (‖q‖ : ℝ) • direction q=q := by
    by_cases hq : q=0
    · simp [hq,direction]
    · simp [direction,smul_smul,norm_ne_zero_iff.mpr hq]
  exact (congrArg rayField h).symm.trans (field_smul ‖q‖ (direction q))

#print axioms kernel_cover
end HBL.TypeIIDynamicSelection.CriticalHartreeEnvelope
