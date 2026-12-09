import HBL.TypeIIDynamicSelection.FrozenMassSlab
import HBL.TypeIIDynamicSelection.GroundEnergyEuler
import HBL.TypeIIDynamicSelection.GroundRelativeEnergy

/-! The physical Euler residual of any frozen near-ground datum is small in
the critical dual norm, uniformly in the finite frame used to represent it. -/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology InnerProductSpace
namespace HBL.TypeIIDynamicSelection.GroundFrozenResidual
open HBL.Modulation.Monopole TerminalMassRigidity QuadraticTypeII QuadraticCriticalDilation QuadraticBubbleCoordinate
open GalerkinMassErrorWork MovingHartreeWork CriticalHartreeEnvelope CriticalHartreeTaylor
open RadialHartreePotentialEnergy FrozenMassSlab GroundRelativeEnergy GroundEnergyEuler

theorem integrable_physical_pair (a v : RayL2) : Integrable (fun r => r^2*
    ⟪complexRadialHartreeNonlinearity (rayField a) r,rayField v r⟫_ℝ) rayMeasure := by
  have env := (kernel_cover (a:=a) (b:=v) (c:=v) (M:=max ‖a‖ ‖v‖)
    (le_max_left _ _) (le_max_right _ _) (le_max_right _ _)).1
  have bounds := cover_bounds a v v
  exact force_integrable (env.mono' (half_meas (field_meas a) (field_meas v)).aestronglyMeasurable
    (.of_forall (half_bound (fun r => (bounds r).1) (fun r => (bounds r).2.1))))

theorem work_difference (a b v : RayL2) :
    work (nonlinDiff (rayField b) (rayField (a-b))) (rayField v)=
      work (complexRadialHartreeNonlinearity (rayField a)) (rayField v)-
      work (complexRadialHartreeNonlinearity (rayField b)) (rayField v) := by
  have fields : (fun y => rayField b y+rayField (a-b) y)=rayField a := by
    funext y
    simp only [rayField,primitive_sub,sub_div,add_sub_cancel]
  unfold work nonlinDiff
  simp only [fields,inner_sub_left,mul_sub]
  exact integral_sub (integrable_physical_pair a v) (integrable_physical_pair b v)

theorem near_ground_residual_at_scale {l : ℝ} (hl : 0<l) {a : RayL2} (ha : ‖a-(ground hl)‖≤1) (v : RayL2) :
    |residualPair a v| ≤ (1+forceConstant ‖(ground hl)‖)*‖a-(ground hl)‖*‖v‖ := by
  have stat : work (complexRadialHartreeNonlinearity (rayField (ground hl))) (rayField v)=⟪(ground hl),v⟫_ℝ :=
    stationary_pair hl v
  have eq : residualPair a v=work (nonlinDiff (rayField (ground hl)) (rayField (a-(ground hl)))) (rayField v)-⟪a-(ground hl),v⟫_ℝ := by
    rw [work_difference,stat,inner_sub_left,residualPair]
    ring
  have lip := force_difference v (le_rfl : ‖(ground hl)‖≤‖(ground hl)‖) ha
  rw [eq]
  apply (abs_sub _ _).trans
  have C := add_le_add lip (abs_real_inner_le_norm (a-(ground hl)) v)
  simpa only [forceConstant,add_mul,one_mul,add_comm] using C

theorem near_ground_residual {a : RayL2} (ha : ‖a-W‖≤1) (v : RayL2) :
    |residualPair a v| ≤ (1+forceConstant ‖W‖)*‖a-W‖*‖v‖ :=
  near_ground_residual_at_scale zero_lt_one ha v

#print axioms near_ground_residual_at_scale
#print axioms near_ground_residual
end HBL.TypeIIDynamicSelection.GroundFrozenResidual
