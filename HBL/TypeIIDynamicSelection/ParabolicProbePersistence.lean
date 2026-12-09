import HBL.TypeIIDynamicSelection.ActualHartreeCriticalNonlinearityScaling
import HBL.TypeIIDynamicSelection.QuadraticCriticalDilation
import HBL.TypeIIDynamicSelection.QuadraticWeakSeparation
import HBL.TypeIIDynamicSelection.TerminalProbeRate

/-! A physical threshold at a small radius cannot disappear on a time interval
of length less than a uniform multiple of the squared radius. The constant
is uniform on the critical energy ball for the original radial equation. -/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology InnerProductSpace ENNReal ContDiff
namespace HBL.TypeIIDynamicSelection.ParabolicProbePersistence
set_option maxHeartbeats 2000000
open HBL.Modulation.Monopole TerminalMassRigidity QuadraticTypeII QuadraticWeakLimit
open QuadraticCriticalDilation QuadraticWeakCompactness

/-- A single time modulus works at unit radius throughout the critical energy ball,
even when the trajectories and their open time intervals vary. -/
theorem unit_radius_persistence (M ε : ℝ) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (Q : ℝ → RayL2) (a b : ℝ),
      satisfiesHartree Q a b → (∀ t ∈ Ioo a b, ‖Q t‖ ≤ M) →
      ∀ x ∈ Ioo a b, ∀ y ∈ Ioo a b, ‖y-x‖ < δ →
      ‖energyPrimitive (Q y) 1 - energyPrimitive (Q x) 1‖ < ε := by
  classical
  by_contra! h
  let d (n : ℕ) : ℝ := 1 / (n+1)
  choose Q a b hQ hM x hx y hy hxy hbad using
    fun n : ℕ => h (d n) (by dsimp [d]; positivity)
  let v (n j : ℕ) := if j = 0 then Q n (y n) else Q n (x n)
  obtain ⟨k,hk,z,hz⟩ := countable_energy_subsequence (q := v) (M := fun _ => M)
    (fun n j => by by_cases hj : j = 0 <;> simp [v,hj,hM n _ (hy n),hM n _ (hx n)])
  have hY (w : RayL2) : Tendsto (fun n => ⟪w,Q (k n) (y (k n))⟫_ℂ) atTop
      (𝓝 ⟪w,z 0⟫_ℂ) := by simpa [v] using (hz 0).2 w
  have hX (w : RayL2) : Tendsto (fun n => ⟪w,Q (k n) (x (k n))⟫_ℂ) atTop
      (𝓝 ⟪w,z 1⟫_ℂ) := by simpa [v] using (hz 1).2 w
  have hd : Tendsto d atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hsmall := squeeze_zero (fun n => norm_nonneg (y n - x n))
    (fun n => (hxy n).le) hd
  have heq : energyPrimitive (z 0) = energyPrimitive (z 1) := by
    apply energyPrimitive_eq_of_testedField
    intro φ hφ hc hs
    obtain ⟨B,hB⟩ := tested_time_lipschitz M φ hφ hc hs
    have hnorm := squeeze_zero (fun n => norm_nonneg
      (testedField φ (Q n (y n)) - testedField φ (Q n (x n))))
      (fun n => hB (Q n) (a n) (b n) (hQ n) (hM n) _ (hx n) _ (hy n))
      (by simpa only [mul_zero] using hsmall.const_mul B)
    have hl := ((testedField_of_weak_energy hY φ hφ.continuous hc).sub
      (testedField_of_weak_energy hX φ hφ.continuous hc)).norm
    exact sub_eq_zero.mp (norm_eq_zero.mp (tendsto_nhds_unique hl (hnorm.comp hk.tendsto_atTop)))
  have hl := ((primitive_at_of_weak hY 1).sub (primitive_at_of_weak hX 1)).norm
  rw [heq, sub_self, norm_zero] at hl
  exact (not_le_of_gt hε) (le_of_tendsto_of_tendsto' tendsto_const_nhds hl (fun n => hbad (k n)))
private theorem primitive_scale_all {R : ℝ} (hR : 0 < R) (q : RayL2) (r : ℝ) :
    energyPrimitive (dilate R hR q) r =
      (((Real.sqrt R)⁻¹ : ℝ) : ℂ) * energyPrimitive q (R*r) := by
  by_cases h : 0 ≤ r
  · exact primitive_dilate hR h q
  · simp [energyPrimitive, Ioc_eq_empty_of_le (le_of_not_ge h),
      Ioc_eq_empty_of_le (mul_nonpos_of_nonneg_of_nonpos hR.le (le_of_not_ge h))]

private theorem ray_scale {R : ℝ} (hR : 0 < R) (q : RayL2) :
    rayField (dilate R hR q) = rescalePhysicalRadiation R (rayField q) := by
  funext r
  by_cases hr : r = 0
  · simp [hr, rayField, rescalePhysicalRadiation]
  · have hS : (Real.sqrt R : ℂ)^2 = (R:ℂ) := by exact_mod_cast Real.sq_sqrt hR.le
    have hR' : (R:ℂ) ≠ 0 := by exact_mod_cast hR.ne'
    have hr' : (r:ℂ) ≠ 0 := by exact_mod_cast hr
    have hS' : (Real.sqrt R : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr hR).ne'
    simp only [rayField,rescalePhysicalRadiation,primitive_scale_all hR,Complex.ofReal_mul,
      Complex.ofReal_inv]
    field_simp
    rw [← hS]
    ring

private def testScale (R : ℝ) (φ : ℝ → ℝ) (x : ℝ) := φ (R⁻¹*x)

private theorem second_testScale (R : ℝ) {φ : ℝ → ℝ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (x : ℝ) :
    deriv (deriv (testScale R φ)) x = R⁻¹^2 * deriv (deriv φ) (R⁻¹*x) := by
  have first (g : ℝ → ℝ) (hg : Differentiable ℝ g) (y : ℝ) :
      deriv (testScale R g) y = deriv g (R⁻¹*y) * R⁻¹ :=
    ((hg _).hasDerivAt.comp y ((hasDerivAt_id y).const_mul R⁻¹) |>.congr_deriv (by simp)).deriv
  rw [show deriv (testScale R φ) = fun y => testScale R (deriv φ) y * R⁻¹ from
    funext (first φ (hφ.differentiable (by norm_num)))]
  have h := (contDiff_infty_iff_deriv.mp (contDiff_infty_iff_deriv.mp hφ).2).1
  have hd : HasDerivAt (fun y => deriv φ (R⁻¹*y)) (deriv (deriv φ) (R⁻¹*x)*R⁻¹) x :=
    ((h _).hasDerivAt.comp x ((hasDerivAt_id x).const_mul R⁻¹)).congr_deriv (by simp)
  change deriv (fun y => deriv φ (R⁻¹*y)*R⁻¹) x = _
  rw [(hd.mul_const R⁻¹).deriv]
  ring

private theorem testScale_support {R : ℝ} (hR : 0 < R) {φ : ℝ → ℝ}
    (hs : tsupport φ ⊆ Ioi 0) : tsupport (testScale R φ) ⊆ Ioi 0 := by
  have hh : tsupport (testScale R φ) ⊆ (fun x : ℝ => R⁻¹*x) ⁻¹' tsupport φ := by
    apply closure_minimal _ ((isClosed_tsupport φ).preimage (continuous_const.mul continuous_id))
    exact fun x hx => subset_closure (show R⁻¹*x ∈ Function.support φ from hx)
  intro x hx
  exact pos_of_mul_pos_right (hs (hh hx)) (inv_pos.mpr hR).le

private theorem field_scale {R : ℝ} (hR : 0 < R) (φ : ℝ → ℝ) (q : RayL2) :
    testedField φ (dilate R hR q) =
      ((R⁻¹ * (Real.sqrt R)⁻¹ : ℝ):ℂ) * testedField (testScale R φ) q := by
  let f (x : ℝ) := energyPrimitive q x * (testScale R φ x : ℂ)
  have hf (r : ℝ) : energyPrimitive (dilate R hR q) r * (φ r:ℂ) =
      (((Real.sqrt R)⁻¹ : ℝ):ℂ) * f (R*r) := by
    simp [primitive_scale_all hR, f, testScale, ←mul_assoc, hR.ne']
  unfold testedField
  simp_rw [hf]
  rw [integral_const_mul, Measure.integral_comp_mul_left f R, abs_of_pos (inv_pos.mpr hR)]
  change _ * ((↑(R⁻¹) : ℂ) * _) = _
  push_cast
  dsimp [f]
  ring

private theorem rhs_scale {R : ℝ} (hR : 0 < R) {φ : ℝ → ℝ}
    (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (q : RayL2) :
    testedRHS φ (dilate R hR q) =
      ((R * (Real.sqrt R)⁻¹ : ℝ):ℂ) * testedRHS (testScale R φ) q := by
  let f (x : ℝ) := energyPrimitive q x * ((deriv (deriv (testScale R φ)) x : ℝ) : ℂ) +
    (x:ℂ) * complexRadialHartreeNonlinearity (rayField q) x * (testScale R φ x : ℂ)
  have hS : (Real.sqrt R : ℂ)^2 = (R:ℂ) := by exact_mod_cast Real.sq_sqrt hR.le
  have hR' : (R:ℂ) ≠ 0 := by exact_mod_cast hR.ne'
  have hS' : (Real.sqrt R : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr hR).ne'
  have he (r : ℝ) : energyPrimitive (dilate R hR q) r * ((deriv (deriv φ) r : ℝ) : ℂ) +
      (r:ℂ) * complexRadialHartreeNonlinearity (rayField (dilate R hR q)) r * (φ r:ℂ) =
      ((R^2 * (Real.sqrt R)⁻¹ : ℝ):ℂ) * f (R*r) := by
    simp only [primitive_scale_all hR,ray_scale hR,actual_Hartree_critical_scaled_nonlinearity _ _ hR,
      f,second_testScale _ hφ,testScale,←mul_assoc,inv_mul_cancel₀ hR.ne',one_mul]
    push_cast
    field_simp
    rw [← hS]
    ring
  unfold testedRHS
  simp_rw [he]
  rw [integral_const_mul,Measure.integral_comp_mul_left f R,abs_of_pos (inv_pos.mpr hR)]
  change _ * (_ * ((↑(R⁻¹):ℂ) * _)) = _
  dsimp [f]
  push_cast
  field_simp

/-- Critical space-time rescaling preserves the tested original Hartree equation. -/
theorem scaled_equation {Q : ℝ → RayL2} {a b R : ℝ} (hR : 0 < R)
    (hQ : satisfiesHartree Q a b) :
    satisfiesHartree (fun s => dilate R hR (Q (R^2*s))) (a/R^2) (b/R^2) := by
  intro s hs φ hφ hc hsupp
  have h2 := pow_pos hR 2
  have ht : R^2*s ∈ Ioo a b := by
    constructor
    · simpa only [mul_comm s] using (div_lt_iff₀ h2).mp hs.1
    · simpa only [mul_comm s] using (lt_div_iff₀ h2).mp hs.2
  have hc' : HasCompactSupport (testScale R φ) := hc.comp_smul (inv_ne_zero hR.ne')
  have hφ' : ContDiff ℝ (⊤ : ℕ∞) (testScale R φ) := hφ.comp (contDiff_const.mul contDiff_id)
  have hd : HasDerivAt (fun v => testedField (testScale R φ) (Q v))
      (testedRHS (testScale R φ) (Q (R^2*s))) (R^2*s) :=
    hQ _ ht _ hφ' hc' (testScale_support hR hsupp)
  change HasDerivAt (fun v => testedField φ (dilate R hR (Q (R^2*v))))
    (testedRHS φ (dilate R hR (Q (R^2*s)))) s
  simp_rw [field_scale hR,rhs_scale hR hφ]
  have hh := (hd.scomp s ((hasDerivAt_id s).const_mul (R^2))).const_mul
    ((R⁻¹ * (Real.sqrt R)⁻¹ : ℝ):ℂ)
  apply hh.congr_deriv
  change ((R⁻¹ * (Real.sqrt R)⁻¹ : ℝ):ℂ) * (((R^2 * 1 : ℝ):ℂ) * _) = _
  rw [←mul_assoc,←Complex.ofReal_mul]
  have fac : (R⁻¹*(Real.sqrt R)⁻¹)*(R^2*1)=R*(Real.sqrt R)⁻¹ := by
    calc
      _ = (R⁻¹*R)*(R*(Real.sqrt R)⁻¹) := by ring
      _ = _ := by rw [inv_mul_cancel₀ hR.ne',one_mul]
  rw [fac]

/-- Uniform parabolic persistence of the normalized physical measurement at every
positive radius. The time constant depends only on the energy bound and error. -/
theorem parabolic_persistence (M ε : ℝ) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (Q : ℝ → RayL2) (a b : ℝ),
      satisfiesHartree Q a b → (∀ t ∈ Ioo a b, ‖Q t‖ ≤ M) →
      ∀ R : ℝ, 0 < R → ∀ x ∈ Ioo a b, ∀ y ∈ Ioo a b, ‖y-x‖ < δ*R^2 →
        |probe (energyPrimitive (Q y)) R - probe (energyPrimitive (Q x)) R| < ε := by
  obtain ⟨δ,hδ,hu⟩ := unit_radius_persistence M ε hε
  refine ⟨δ,hδ,fun Q a b hQ hM R hR x hx y hy hxy => ?_⟩
  have h2 := pow_pos hR 2
  let V (s : ℝ) := dilate R hR (Q (R^2*s))
  have renorm (s : ℝ) : R^2*(s/R^2) = s := by field_simp
  have mem {s : ℝ} (h : s∈Ioo a b) : s/R^2∈Ioo (a/R^2) (b/R^2) :=
    ⟨(div_lt_div_iff_of_pos_right h2).mpr h.1,(div_lt_div_iff_of_pos_right h2).mpr h.2⟩
  have ball (s : ℝ) (hs : s∈Ioo (a/R^2) (b/R^2)) : ‖V s‖≤M := by
    unfold V
    rw [dilate_isometry]
    apply hM
    exact ⟨by simpa only [mul_comm s] using (div_lt_iff₀ h2).mp hs.1,
      by simpa only [mul_comm s] using (lt_div_iff₀ h2).mp hs.2⟩
  have span : ‖y/R^2-x/R^2‖<δ := by
    rw [←sub_div,norm_div,Real.norm_of_nonneg h2.le]
    exact (div_lt_iff₀ h2).mpr hxy
  have close := hu V _ _ (scaled_equation hR hQ) ball _ (mem hx) _ (mem hy) span
  have iden (s : ℝ) : ‖energyPrimitive (V (s/R^2)) 1‖ = probe (energyPrimitive (Q s)) R := by
    dsimp only [V]
    rw [renorm,primitive_dilate hR (by norm_num : (0:ℝ)≤1), norm_smul, Real.norm_of_nonneg
      (inv_nonneg.mpr (Real.sqrt_nonneg R)),mul_one]
    simp only [probe,div_eq_inv_mul]
  rw [←iden y,←iden x]
  exact (abs_norm_sub_norm_le _ _).trans_lt close

/-- Near any finite right endpoint of an energy-bounded Hartree trajectory,
every sufficiently small radius meeting the half threshold lies inside a
backward parabolic cone. No terminal trace or assumed concentration law
occurs among the inputs. -/
theorem terminal_parabolic_rate (M : ℝ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (Q : ℝ → RayL2) (a T : ℝ), a<T →
      satisfiesHartree Q a T → (∀ t ∈ Ioo a T, ‖Q t‖≤M) →
      ∃ r₀ : ℝ, 0<r₀ ∧ ∀ r : ℝ, 0<r → r<r₀ → ∀ t ∈ Ioo a T,
      1/2 ≤ probe (energyPrimitive (Q t)) r → δ*r^2 ≤ T-t := by
  obtain ⟨δ,hδ,hp⟩ := parabolic_persistence M (1/8) (by norm_num)
  exact ⟨δ,hδ,fun Q a T ha law energy =>
    TerminalProbeRate.detected_radius_time_bound ha energy (hp Q a T law energy)⟩

#print axioms unit_radius_persistence
#print axioms scaled_equation
#print axioms parabolic_persistence
#print axioms terminal_parabolic_rate
end HBL.TypeIIDynamicSelection.ParabolicProbePersistence
