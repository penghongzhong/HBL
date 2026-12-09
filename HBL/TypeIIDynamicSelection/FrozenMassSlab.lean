import HBL.TypeIIDynamicSelection.GalerkinMassErrorWork
import HBL.TypeIIDynamicSelection.CriticalHartreeTaylor

/-! A single physical-time slab controls the difference of the global
radial masses of the error. Constants are independent of the projection. -/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology InnerProductSpace BigOperators
namespace HBL.TypeIIDynamicSelection.FrozenMassSlab
open TerminalMassRigidity QuadraticTypeII QuadraticGalerkinODE QuadraticGalerkinHartree
open QuadraticGalerkinFlow QuadraticGalerkinHierarchy QuadraticGalerkinSequence
open QuadraticGalerkinPhysicalMass MovingHartreeWork CriticalHartreeEnvelope
open GalerkinMassErrorWork CriticalHartreeTaylor
variable {ι : Type*} [Fintype ι] (E : Frame ι)

def forceConstant (M : ℝ) := 127*cost (max 1 M)

theorem frozen_slab_mass {X : ℝ→State ι} (a : State ι) {s t M U η : ℝ} (hst : s≤t)
    (hU : U≤1) (hη : 0≤η) (ha : ‖model E a‖≤M)
    (res : ∀ y : State ι, |residualPair (model E a) (model E y)|≤η*‖model E y‖)
    (evolve : ∀ r∈Icc s t, HasDerivAt X (rhs E (X r)) r)
    (tube : ∀ r∈Icc s t, ‖model E (X r-a)‖≤U) :
    |mass (X t-a)-mass (X s-a)| ≤ 2*(η*U+forceConstant M*U^2)*(t-s) := by
  let A := model E a
  let g := fun r => model E (X r-a)
  let d := fun r => (-Complex.I) • g r
  let F := fun r => 2*(residualPair A (d r)+work (nonlinDiff (rayField A) (rayField (g r))) (rayField (d r)))
  have cc : 0≤forceConstant M := mul_nonneg (by norm_num) (cost_nonneg _)
  have dnorm r : ‖d r‖=‖g r‖ := by simp [d,norm_smul]
  have hs r (hr : r∈Icc s t) : HasDerivAt (fun v => mass (X v-a)) (F r) r :=
    frozen_mass_derivative E a (evolve r hr)
  have bb r (hr : r∈Ico s t) : ‖F r‖≤2*(η*U+forceConstant M*U^2) := by
    have b : ‖g r‖≤U := tube r (Ico_subset_Icc_self hr)
    have aa := res ((-Complex.I) • (X r-a))
    rw [model_scale_state] at aa
    change |residualPair A (d r)|≤η*‖d r‖ at aa
    have n := force_difference (d r) ha (b.trans hU)
    rw [dnorm] at aa n
    change |work (nonlinDiff (rayField A) (rayField (g r))) (rayField (d r))|≤forceConstant M*‖g r‖*‖g r‖ at n
    have B := (abs_add_le _ _).trans (add_le_add aa n)
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ)≤2)]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply B.trans
    rw [mul_assoc,←sq]
    exact add_le_add (mul_le_mul_of_nonneg_left b hη)
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) b 2) cc)
  simpa only [Real.norm_eq_abs] using
    norm_image_sub_le_of_norm_deriv_le_segment' (fun r hr => (hs r hr).hasDerivWithinAt) bb
      t (right_mem_Icc.mpr hst)

set_option maxHeartbeats 2500000 in
theorem mass_on_ball_le (x a : State ι) {R : ℝ} (hr : 0≤R) :
    (∫ r in (0:ℝ)..R, ‖massField E x r-massField E a r‖^2) ≤ mass (x-a) := by
  let f := massField E (x-a)
  have sub (r : ℝ) : f r=massField E x r-massField E a r := by
    simp only [f,massField,Pi.sub_apply,sub_mul,Finset.sum_sub_distrib]
  have mp : MemLp f 2 volume := by
    change MemLp (fun r => ∑ j, (x-a) j*(E.test j r:ℂ)) 2 volume
    apply memLp_finsetSum
    intro j _
    exact (continuous_const.mul (Complex.continuous_ofReal.comp (E.smooth j).continuous)).memLp_of_hasCompactSupport
      (((E.compact j).comp_left (g:=Complex.ofReal) rfl).mul_left)
  have ii : Integrable (fun r => ‖f r‖^2) := mp.integrable_norm_pow (by norm_num : (2:ℕ)≠0)
  calc
    _ = ∫ r in (0:ℝ)..R, ‖f r‖^2 := intervalIntegral.integral_congr (fun r _ => by rw [sub r])
    _ ≤ ∫ r, ‖f r‖^2 := by
      rw [intervalIntegral.integral_of_le hr]
      exact setIntegral_le_integral ii (.of_forall fun _ => sq_nonneg _)
    _ = _ := physical_mass E (x-a)

theorem orbit_frozen_mass_on_ball (k : ℕ) (T : ℝ) (z : Fin (count k)→ℂ)
    {s R M U η : ℝ} (hs : s≤T) (hR : 0≤R) (hU : U≤1) (hη : 0≤η)
    (hM : ‖model (frame k) z‖≤M)
    (res : ∀ y : State (Fin (count k)), |residualPair (model (frame k) z) (model (frame k) y)|≤η*‖model (frame k) y‖)
    (tube : ∀ t∈Icc s T, ‖orbit k T z t-model (frame k) z‖≤U) :
    (∫ r in (0:ℝ)..R, ‖energyPrimitive (orbit k T z s) r-energyPrimitive (orbit k T z T) r‖^2) ≤
      2*(η*U+forceConstant M*U^2)*(T-s) := by
  have slab := frozen_slab_mass (frame k) (X:=coordinate k T z) z hs hU hη hM res
    (fun t _ => coordinate_equation k T z t)
    (fun t ht => (model_sub_state (frame k) _ _).symm ▸ tube t ht)
  have z0 : mass (0 : State (Fin (count k)))=0 := by simp [mass]
  rw [coordinate_start,sub_self,z0,zero_sub,abs_neg] at slab
  have ball := mass_on_ball_le (frame k) (coordinate k T z s) z hR
  simp only [orbit,coordinate_start,primitive_model]
  exact ball.trans ((le_abs_self _).trans slab)

#print axioms frozen_slab_mass
#print axioms orbit_frozen_mass_on_ball
end HBL.TypeIIDynamicSelection.FrozenMassSlab
