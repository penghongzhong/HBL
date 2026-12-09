import HBL.TypeIIDynamicSelection.GroundMassThreshold
import HBL.TypeIIDynamicSelection.QuadraticGalerkinGroundCutoff
import HBL.TypeIIDynamicSelection.QuadraticGalerkinVanishingMass

/-! At unit width the smooth annular ground cutoffs approximate the
critical-energy coordinate, the interior mass and the value at the crossing. -/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology InnerProductSpace
namespace HBL.TypeIIDynamicSelection.GroundCoreApproximants
open TerminalMassRigidity QuadraticGalerkinTests QuadraticGalerkinHierarchy
open QuadraticGalerkinEnergyDensity QuadraticGalerkinGroundCutoff QuadraticBubbleCoordinate
open DynamicMassRadius MassRadiusLimit QuadraticWeakLimit GalerkinConsistency GroundMassThreshold

theorem primitive_real_test {f : ℝ→ℝ} (h : Test f) {r : ℝ} (hr : 0≤r) :
    energyPrimitive (smoothRay f h) r=(f r:ℂ) := by
  have c : Continuous (fun x : ℝ => ((deriv f x:ℝ):ℂ)) :=
    Complex.continuous_ofReal.comp (h.1.continuous_deriv (by norm_num))
  have f0 : f 0=0 := image_eq_zero_of_notMem_tsupport
    (fun hh => lt_irrefl (0:ℝ) (h.2.2 hh))
  rw [energyPrimitive,integral_congr_ae (ae_restrict_of_ae (smoothRay_ae f h)),
    ←intervalIntegral.integral_of_le hr,intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x _ => (h.1.differentiable (by simp) x).hasDerivAt.ofReal_comp) (c.intervalIntegrable _ _),
    f0,Complex.ofReal_zero,sub_zero]

theorem unit_cutoff_limits :
    ∃ (w : ℝ) (f : ℕ→ℝ→ℝ) (hf : ∀ n, Test (f n)),
      0<w ∧ w^2=1/2 ∧
      Tendsto (fun n => smoothRay (f n) (hf n)) atTop (𝓝 (ground (l:=1) zero_lt_one)) ∧
      Tendsto (fun n => ∫ x in (0:ℝ)..1, (f n x)^2) atTop (𝓝 massFraction) ∧
      Tendsto (fun n => f n 1) atTop (𝓝 w) := by
  let f := profile 1
  let q := fun n => smoothRay (f n) (profile_test 1 n)
  let G := ground (l:=1) zero_lt_one
  have strong : Tendsto q atTop (𝓝 G) := tendsto_iff_norm_sub_tendsto_zero.mpr (cutoff_converges zero_lt_one)
  have weak : WeakTo q G := fun v => ((continuous_const.inner continuous_id).tendsto G).comp strong
  let w := bubbleMassField 1 1
  have wp : 0<w := by dsimp [w,bubbleMassField,HBL.Modulation.bubble]; positivity
  have sq : w^2=1/2 := by
    simp only [w,bubbleMassField,HBL.Modulation.bubble,Real.sqrt_one,one_mul,one_pow,inv_pow,
      Real.sq_sqrt (by norm_num : (0:ℝ)≤1+1)]
    norm_num
  have at1 := primitive_at_of_weak weak 1
  have v : Tendsto (fun n => (energyPrimitive (q n) 1).re) atTop (𝓝 (energyPrimitive G 1).re) :=
    Complex.continuous_re.continuousAt.tendsto.comp at1
  have aq (n : ℕ) : energyPrimitive (q n) 1=((f n 1:ℝ):ℂ) := primitive_real_test _ zero_le_one
  have ag : energyPrimitive G 1=(w:ℂ) := ground_primitive zero_lt_one zero_lt_one
  simp only [aq,ag,Complex.ofReal_re] at v
  have energyMass := massAt_lim weak (R:=1) zero_lt_one
  have mass (n : ℕ) : ballMass (q n) 1=∫ x in (0:ℝ)..1, (f n x)^2 := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [uIcc_of_le zero_le_one] at hx
    change ‖energyPrimitive (q n) x‖^2=(f n x)^2
    rw [show energyPrimitive (q n) x=((f n x:ℝ):ℂ) from primitive_real_test _ hx.1,
      Complex.norm_real,Real.norm_eq_abs,sq_abs]
  have gm : ballMass G 1=massFraction := by
    simpa only [G,inv_one,one_pow,mul_one] using ground_mass_at_width (L:=1) zero_lt_one
  simp only [mass,gm] at energyMass
  exact ⟨w,f,profile_test 1,wp,sq,strong,energyMass,v⟩

#print axioms primitive_real_test
#print axioms unit_cutoff_limits
end HBL.TypeIIDynamicSelection.GroundCoreApproximants
