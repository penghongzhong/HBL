import HBL.TypeIIDynamicSelection.QuadraticGalerkinPhysicalMass

/-! Simultaneous approximation of a compact smooth primitive and its derivative
by the very same real Galerkin coefficient vector. -/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology BigOperators InnerProductSpace
namespace HBL.TypeIIDynamicSelection.QuadraticGalerkinJointDensity
open TerminalMassRigidity QuadraticGalerkinHartree QuadraticGalerkinFlow QuadraticGalerkinTests
open QuadraticGalerkinHierarchy QuadraticGalerkinEnergyDensity QuadraticGalerkinPhysicalMass

private theorem test_mem (φ : ℝ → ℝ) (h : Test φ) :
    MemLp (fun r => (φ r:ℂ)) 2 volume :=
  (Complex.continuous_ofReal.comp h.1.continuous).memLp_of_hasCompactSupport
    (h.2.1.comp_left (g:=Complex.ofReal) rfl)

def testMass (φ : ℝ → ℝ) (h : Test φ) : RayL2 := (test_mem φ h).toLp _
theorem testMass_ae (φ : ℝ → ℝ) (h : Test φ) : (testMass φ h : ℝ → ℂ) =ᵐ[volume] fun r => (φ r:ℂ) :=
  (test_mem φ h).coeFn_toLp

private theorem mass_mem {ι : Type*} [Fintype ι] (E : Frame ι) (z : ι → ℂ) :
    MemLp (massField E z) 2 volume := by
  apply memLp_finsetSum Finset.univ
  intro j _
  exact ((Complex.continuous_ofReal.comp (E.smooth j).continuous).memLp_of_hasCompactSupport
    ((E.compact j).comp_left (g:=Complex.ofReal) rfl)).const_mul' _

def primitiveModel {ι : Type*} [Fintype ι] (E : Frame ι) (z : ι → ℂ) : RayL2 := (mass_mem E z).toLp _
theorem primitiveModel_ae {ι : Type*} [Fintype ι] (E : Frame ι) (z : ι → ℂ) :
    (primitiveModel E z : ℝ → ℂ) =ᵐ[volume] massField E z := (mass_mem E z).coeFn_toLp

private theorem squared_norm (u : RayL2) : ‖u‖^2 = ∫ r, ‖u r‖^2 := by
  rw [←real_inner_self_eq_norm_sq,L2.inner_def]
  simp only [real_inner_self_eq_norm_sq]

theorem norm_primitiveModel {ι : Type*} [Fintype ι] (E : Frame ι) (z : ι → ℂ) :
    ‖primitiveModel E z‖=Real.sqrt (QuadraticGalerkinODE.mass z) := by
  have h : ‖primitiveModel E z‖^2=QuadraticGalerkinODE.mass z := by
    rw [squared_norm,←physical_mass E z]
    apply integral_congr_ae
    filter_upwards [primitiveModel_ae E z] with r hr
    rw [hr]
  rw [←h,Real.sqrt_sq (norm_nonneg _)]

theorem norm_testMass (φ : ℝ → ℝ) (h : Test φ) : ‖testMass φ h‖=Real.sqrt (∫ r, (φ r)^2) := by
  have sq : ‖testMass φ h‖^2=∫ r, (φ r)^2 := by
    rw [squared_norm]
    apply integral_congr_ae
    filter_upwards [testMass_ae φ h] with r hr
    simp only [hr,Complex.norm_real,Real.norm_eq_abs,sq_abs]
  rw [←sq,Real.sqrt_sq (norm_nonneg _)]

private def windowBox (k : ℕ) : RayL2 :=
  indicatorConstLp 2 (s:=QuadraticGalerkinTests.window k) measurableSet_Icc (by
    change volume (Icc _ _) ≠ ⊤
    rw [Real.volume_Icc]
    exact ENNReal.ofReal_ne_top) (1:ℂ)

private theorem mass_window {φ ψ : ℝ → ℝ} {k : ℕ} {δ : ℝ}
    (hφ : Test φ) (hψ : Test ψ) (sφ : tsupport φ ⊆ QuadraticGalerkinTests.window k)
    (sψ : tsupport ψ ⊆ QuadraticGalerkinTests.window k)
    (h : ∀ x ∈ QuadraticGalerkinTests.window k, |φ x-ψ x|≤δ) :
    ‖testMass φ hφ-testMass ψ hψ‖≤δ*‖windowBox k‖ := by
  have box_ae : (windowBox k : ℝ → ℂ) =ᵐ[volume]
      (QuadraticGalerkinTests.window k).indicator (fun _ => (1:ℂ)) := indicatorConstLp_coeFn
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [Lp.coeFn_sub (testMass φ hφ) (testMass ψ hψ),
    testMass_ae φ hφ,testMass_ae ψ hψ,box_ae] with r hd hv hw hb
  rw [hd,Pi.sub_apply,hv,hw,hb,←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
  by_cases hr : r∈QuadraticGalerkinTests.window k
  · simpa only [indicator_of_mem hr,norm_one,mul_one] using h r hr
  · simp only [image_eq_zero_of_notMem_tsupport (fun h => hr (sφ h)),
      image_eq_zero_of_notMem_tsupport (fun h => hr (sψ h)),sub_self,abs_zero,
      indicator_of_notMem hr,norm_zero,mul_zero,le_refl]

theorem eventually_approximate_test_H1 {φ : ℝ → ℝ} (h : Test φ) {ε : ℝ} (he : 0<ε) :
    ∀ᶠ n in atTop, ∃ z : Fin (count n) → ℝ,
      ‖model (frame n) (fun i => (z i:ℂ))-smoothRay φ h‖<ε ∧
      ‖primitiveModel (frame n) (fun i => (z i:ℂ))-testMass φ h‖<ε := by
  obtain ⟨k,hk,a⟩ := dense_tests h
  obtain ⟨C,hC,T⟩ := energy_window_modulus k
  let D := max C ‖windowBox k‖
  have d0 : 0≤D := hC.trans (le_max_left _ _)
  have den : 0<D+1 := by linarith
  let δ := ε/(D+1)
  have hd : 0<δ := div_pos he den
  have sm : δ*D<ε := calc
    δ*D < δ*(D+1) := mul_lt_mul_of_pos_left (by linarith) hd
    _ = ε := div_mul_cancel₀ _ den.ne'
  obtain ⟨j,hj,app⟩ := a δ hd
  have e := T h (family_test j) hk hj hd.le (fun r hr => (app r hr).2)
  have p := mass_window h (family_test j) hk hj (fun r hr => (app r hr).1)
  filter_upwards [eventually_gt_atTop j] with n hn
  obtain ⟨z,rep,hz,_⟩ := represented_mass_ray_real j n hn
  have pp : primitiveModel (frame n) (fun i => (z i:ℂ))=testMass (family j) (family_test j) := by
    apply Lp.ext
    filter_upwards [primitiveModel_ae (frame n) (fun i => (z i:ℂ)),testMass_ae (family j) (family_test j)] with r h₁ h₂
    rw [h₁,h₂,rep]
  refine ⟨z,?_,?_⟩
  · rw [hz,norm_sub_rev]
    exact (e.trans (mul_le_mul_of_nonneg_left (le_max_left _ _) hd.le)).trans_lt sm
  · rw [pp,norm_sub_rev]
    exact (p.trans (mul_le_mul_of_nonneg_left (le_max_right _ _) hd.le)).trans_lt sm

theorem eventually_approximate_test_real_mass {φ : ℝ → ℝ} (h : Test φ) {ε : ℝ} (he : 0<ε) :
    ∀ᶠ n in atTop, ∃ z : Fin (count n) → ℝ,
      ‖model (frame n) (fun i => (z i:ℂ))-smoothRay φ h‖<ε ∧
      Real.sqrt (QuadraticGalerkinODE.mass (fun i => (z i:ℂ))) < Real.sqrt (∫ r, (φ r)^2)+ε := by
  filter_upwards [eventually_approximate_test_H1 h he] with n hn
  obtain ⟨z,d,m⟩ := hn
  refine ⟨z,d,?_⟩
  have hh := norm_sub_norm_le (primitiveModel (frame n) (fun i => (z i:ℂ))) (testMass φ h)
  rw [norm_primitiveModel,norm_testMass] at hh
  linarith

#print axioms eventually_approximate_test_H1
#print axioms eventually_approximate_test_real_mass
end HBL.TypeIIDynamicSelection.QuadraticGalerkinJointDensity
