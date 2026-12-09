import HBL.TypeIIDynamicSelection.CompactHartreeHessian
import HBL.TypeIIDynamicSelection.CriticalHartreeTaylor
import HBL.TypeIIDynamicSelection.QuadraticBubbleCoordinate

/-! Local mass controls the negative part of the nonlinear relative Hamiltonian
at the unit stationary bubble, uniformly over radial energy directions. -/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology InnerProductSpace
namespace HBL.TypeIIDynamicSelection.GroundRelativeEnergy
open HBL.Modulation TerminalMassRigidity QuadraticTypeII QuadraticWeakLimit QuadraticBubbleCoordinate
open QuadraticStaticHessian MovingHartreeWork CriticalHartreeEnvelope CriticalHartreeTaylor
open CompactHartreeHessian RadialHartreePotentialEnergy

abbrev W : RayL2 := ground (l:=1) zero_lt_one

def relativeAt (w g : RayL2) : ℝ :=
  ‖g‖^2/2+relativePotential (rayField w) (rayField g)

abbrev relativeHamiltonian (g : RayL2) := relativeAt W g

theorem ground_field {r : ℝ} (hr : 0<r) : rayField W r=(bubble r:ℂ) := by
  rw [rayField,ground_primitive zero_lt_one hr]
  simp only [bubbleMassField,Real.sqrt_one,mul_one,one_mul,Complex.ofReal_mul]
  field_simp [show (r:ℂ)≠0 by exact_mod_cast hr.ne']

theorem compact_ground_pair {η : ℝ} (hη : 0<η) :
    ∃ R : ℝ, 0<R ∧ ∀ g : RayL2,
      pair (rayField W) (rayField g) (rayField g)≤21*localMass g R+η*‖g‖^2 := by
  obtain ⟨R,hR,hg⟩ := relative_garding hη
  refine ⟨R,hR,fun q => ?_⟩
  let f := fun r => (rayField q r).re
  let g := fun r => (rayField q r).im
  have a := (field_meas q)
  obtain ⟨iF,iG⟩ := component_integrable q
  have form := (physical_hessian_identity f g (Complex.continuous_re.measurable.comp a)
    (Complex.continuous_im.measurable.comp a) iF iG).2
  have pos : ∀ᵐ r : ℝ ∂rayMeasure, 0<r := ae_restrict_mem measurableSet_Ioi
  have identity : pair (rayField W) (rayField q) (rayField q)=
      ∫ z, halfBackground (fun r => (bubble r:ℂ)) (rayField q) (rayField q) z ∂rayMeasure.prod rayMeasure := by
    apply integral_congr_ae
    filter_upwards [(Measure.quasiMeasurePreserving_fst (μ:=rayMeasure) (ν:=rayMeasure)).ae pos,
      (Measure.quasiMeasurePreserving_snd (μ:=rayMeasure) (ν:=rayMeasure)).ae pos] with z hx hy
    unfold halfBackground
    rw [ground_field hx,ground_field hy]
  rw [identity]
  change kinetic f+kinetic g-(∫ z, halfBackground (fun r => (bubble r:ℂ)) (rayField q) (rayField q) z
    ∂rayMeasure.prod rayMeasure) = realForm f+imagForm g at form
  have gard := hg q
  change kinetic f+kinetic g-21*localMass q R-η*‖q‖^2≤realForm f+imagForm g at gard
  linarith only [gard,form]

/-- Both bounds concern the exact nonlinear relative energy, including its
cubic and higher terms. The radius and constants are independent of the direction. -/
theorem nonlinear_garding_of_compact (w : RayL2) (L : ℝ)
    (compact : ∀ η : ℝ, 0<η → ∃ R : ℝ, 0<R ∧ ∀ g : RayL2,
      pair (rayField w) (rayField g) (rayField g)≤L*localMass g R+η*‖g‖^2) :
    ∃ R ρ C : ℝ, 0<R ∧ 0<ρ ∧ 0<C ∧ ∀ g : RayL2, ‖g‖≤ρ →
      ‖g‖^2/4≤relativeAt w g+(L/2)*localMass g R ∧
      |relativeAt w g|≤C*‖g‖^2 := by
  obtain ⟨R,hR,b⟩ := compact (1/4) (by norm_num)
  let D := cost (max 1 ‖w‖)
  let A := 120*D
  have hd : 0≤D := cost_nonneg _
  have ha : 0≤A := mul_nonneg (by norm_num) hd
  let ρ := (8*(A+1))⁻¹
  have hp : 0<ρ := by dsimp [ρ]; positivity
  have h1 : ρ≤1 := by
    rw [show ρ=1/(8*(A+1)) by simp [ρ]]
    exact (div_le_iff₀ (by positivity)).mpr (by linarith)
  refine ⟨R,ρ,1+7*D,hR,hp,by linarith,fun q hq => ?_⟩
  let Q := ‖q‖
  let H := pair (rayField w) (rayField q) (rayField q)
  let P := relativePotential (rayField w) (rayField q)
  have q0 : 0≤Q := norm_nonneg q
  have t := potential_taylor (v:=w) (M:=‖w‖) le_rfl (hq.trans h1)
  change |P+(1/2:ℝ)*H|≤A*Q^3 at t
  have small : A*Q≤1/8 := by
    have u : Q≤1/(8*(A+1)) := by simpa only [ρ,one_div] using hq
    have h := (le_div_iff₀ (by positivity : (0:ℝ)<8*(A+1))).mp u
    nlinarith only [h,q0]
  have rem : A*Q^3≤Q^2/8 := by
    nlinarith only [mul_le_mul_of_nonneg_right small (sq_nonneg Q)]
  have t' := abs_le.mp (t.trans rem)
  have low := b q
  change H≤L*localMass q R+1/4*Q^2 at low
  have high := hessian_bound (v:=w) q q (M:=‖w‖) le_rfl
  change |H|≤7*D*Q*Q at high
  have hh := abs_le.mp high
  change Q^2/4≤Q^2/2+P+_ ∧ |Q^2/2+P|≤(1+7*D)*Q^2
  constructor
  · linarith only [low,t'.1]
  · rw [abs_le]
    constructor <;> nlinarith only [hh.1,hh.2,t'.1,t'.2,sq_nonneg Q,mul_nonneg hd (sq_nonneg Q)]

theorem nonlinear_garding :
    ∃ R ρ C : ℝ, 0<R ∧ 0<ρ ∧ 0<C ∧ ∀ g : RayL2, ‖g‖≤ρ →
      ‖g‖^2/4≤relativeHamiltonian g+(21/2:ℝ)*localMass g R ∧
      |relativeHamiltonian g|≤C*‖g‖^2 := by
  exact nonlinear_garding_of_compact W 21 (fun _ h => compact_ground_pair h)

#print axioms ground_field
#print axioms compact_ground_pair
#print axioms nonlinear_garding_of_compact
#print axioms nonlinear_garding
end HBL.TypeIIDynamicSelection.GroundRelativeEnergy
