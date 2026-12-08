import HBL.TypeIIDynamicSelection.QuadraticGalerkinPhysicalMass
import HBL.TypeIIDynamicSelection.QuadraticWeakTube

/-! A detected positive-radius bubble at an interior time forces positive
conserved terminal mass. The bound is uniform in the Galerkin dimension. -/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology InnerProductSpace BigOperators
namespace HBL.TypeIIDynamicSelection.QuadraticGalerkinMassObstruction
open TerminalMassRigidity QuadraticTypeII QuadraticGalerkinHartree QuadraticGalerkinFlow
open QuadraticGalerkinSequence QuadraticGalerkinHierarchy QuadraticGalerkinPhysicalMass

/-- The half-line Sobolev interpolation inequality for the actual mass
field and the corresponding Galerkin energy coordinate. -/
theorem massField_interpolation {ι : Type*} [Fintype ι] (E : Frame ι) (z : ι → ℂ)
    {r : ℝ} (hr : 0≤r) :
    ‖massField E z r‖^2≤2*Real.sqrt (QuadraticGalerkinODE.mass z)*‖model E z‖ := by
  classical
  let F := massField E z
  let G := jet E z
  have mem : MemLp F 2 volume := by
    apply memLp_finsetSum Finset.univ
    intro j _
    exact ((Complex.continuous_ofReal.comp (E.smooth j).continuous).memLp_of_hasCompactSupport
      ((E.compact j).comp_left (g:=Complex.ofReal) rfl)).const_mul' _
  let u : RayL2 := mem.toLp F
  let s := Ioc (0:ℝ) r
  have memV : MemLp (s.indicator F) 2 volume := by
    apply mem.indicator
    first | exact (measurableSet_Ioc : MeasurableSet s).nullMeasurableSet
          | exact (measurableSet_Ioc : MeasurableSet s)
  let v : RayL2 := memV.toLp _
  have uae : (u : ℝ → ℂ) =ᵐ[volume] F := mem.coeFn_toLp
  have vae : (v : ℝ → ℂ) =ᵐ[volume] s.indicator F := memV.coeFn_toLp
  have cap : ‖v‖≤‖u‖ := by
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [uae,vae] with x h₁ h₂
    rw [h₁,h₂]
    by_cases h : x∈s <;> simp [h]
  have usq : ‖u‖^2=QuadraticGalerkinODE.mass z := by
    rw [←real_inner_self_eq_norm_sq,L2.inner_def,←physical_mass E z]
    apply integral_congr_ae
    filter_upwards [uae] with x hx
    rw [real_inner_self_eq_norm_sq,hx]
  have ulen : Real.sqrt (QuadraticGalerkinODE.mass z)=‖u‖ := by
    rw [←usq,Real.sqrt_sq (norm_nonneg _)]
  have zero : F 0=0 := by
    change (∑ i, z i*(E.test i 0:ℂ))=_
    apply Finset.sum_eq_zero
    intro j _
    have h : (0:ℝ)∉tsupport (E.test j) := fun h => (lt_irrefl (0:ℝ)) (E.positive j h)
    simp [image_eq_zero_of_notMem_tsupport h]
  have cF : Continuous F := continuous_iff_continuousAt.mpr (fun x => (hasDerivAt_massField E z x).continuousAt)
  have cG : Continuous G := by
    apply continuous_finsetSum
    intro j _
    exact continuous_const.mul (Complex.continuous_ofReal.comp ((E.smooth j).continuous_deriv (by simp)))
  have derivative (x : ℝ) := (hasDerivAt_massField E z x).norm_sq
  have cH : Continuous (fun x => 2*⟪F x,G x⟫_ℝ) := continuous_const.mul (cF.inner cG)
  have ftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a:=(0:ℝ)) (b:=r)
    (fun x _ => derivative x) (cH.intervalIntegrable 0 r)
  change (∫ x in 0..r, 2*⟪F x,G x⟫_ℝ)=‖F r‖^2-‖F 0‖^2 at ftc
  rw [zero,norm_zero,zero_pow (by decide : 2≠0),sub_zero,intervalIntegral.integral_of_le hr,integral_const_mul] at ftc
  have pair : ⟪v,model E z⟫_ℝ=∫ x in s, ⟪F x,G x⟫_ℝ := by
    rw [L2.inner_def,← integral_indicator measurableSet_Ioc]
    apply integral_congr_ae
    filter_upwards [vae,model_ae E z] with x h₁ h₂
    rw [h₁,h₂]
    by_cases h : x∈Ioc (0:ℝ) r <;> simp [s,h,G]
  change ‖F r‖^2≤_
  rw [←ftc,←pair,ulen,mul_assoc]
  exact mul_le_mul_of_nonneg_left ((real_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_right cap (norm_nonneg _))) zero_le_two

/-- A bubble detected at one fixed interior time already imposes a lower
bound on the coefficients at the (possibly different) terminal time. -/
theorem terminal_mass_lower (k : ℕ) (τ : ℝ) (z : Fin (count k) → ℂ) (t : ℝ)
    {r M : ℝ} (hr : 0<r) (hM : 0<M) (bound : ‖orbit k τ z t‖≤M)
    (detect : 1/2≤probe (energyPrimitive (orbit k τ z t)) r) :
    r^2/(64*M^2)≤QuadraticGalerkinODE.mass z := by
  let x := coordinate k τ z t
  have inter := massField_interpolation (frame k) x hr.le
  rw [show QuadraticGalerkinODE.mass x = _ from coordinate_mass k τ z t] at inter
  rw [probe,orbit,primitive_model] at detect
  have d₁ := (le_div_iff₀ (Real.sqrt_pos.mpr hr)).1 detect
  change 1/2*Real.sqrt r≤‖massField (frame k) x r‖ at d₁
  have d₂ := pow_le_pow_left₀ (by positivity) d₁ 2
  rw [mul_pow,Real.sq_sqrt hr.le] at d₂
  have inter' := inter.trans (mul_le_mul_of_nonneg_left bound (by positivity))
  have mid : r≤8*Real.sqrt (QuadraticGalerkinODE.mass z)*M := by linarith
  have fin := pow_le_pow_left₀ hr.le mid 2
  have mz : 0≤QuadraticGalerkinODE.mass z := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  apply (div_le_iff₀ (by positivity : 0<64*M^2)).2
  simp only [mul_pow,Real.sq_sqrt mz] at fin
  linarith

#print axioms massField_interpolation
#print axioms terminal_mass_lower
end HBL.TypeIIDynamicSelection.QuadraticGalerkinMassObstruction
