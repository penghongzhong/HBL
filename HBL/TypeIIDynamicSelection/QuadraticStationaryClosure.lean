import HBL.TypeIIDynamicSelection.QuadraticSecondEquation
import HBL.TypeIIDynamicSelection.QuadraticStaticCore
import HBL.MonopoleStaticRadialBound

/-! The uncut bubble and the two actually constructed real corrections
are a single stationary core of the radial Hartree expansion. -/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff
namespace HBL.TypeIIDynamicSelection.QuadraticStationaryClosure
open HBL.Modulation HBL.Modulation.Monopole HBL.Modulation.AffineTail
open HBL.TypeIIDynamicSelection.QuadraticSecondEquation
open HBL.TypeIIDynamicSelection.QuadraticSecondSource
open HBL.TypeIIDynamicSelection.QuadraticCoreTaylor
open HBL.TypeIIDynamicSelection.QuadraticStaticCore
open HBL.TypeIIDynamicSelection.QuadraticCorePotential (decay)
open HBL.TypeIIDynamicSelection.QuadraticPhysicalDensity (firstOrder)

private abbrev W := bubble
private abbrev X := monopoleRadialProfile
private abbrev f₁ := fun t => W t^3*X t
private abbrev f₂ := fun t => W t^2*X t^2
private abbrev xBound := monopoleRadialBoundConstant

private theorem first_rows {r : ℝ} (hr : 0 < r) : rowIntegrable r f₁ ∧ rowIntegrable r f₂ := by
  have mw := bubble_contDiff_infty.continuous.measurable
  have mx : Measurable X := monopoleProfile_continuous.measurable.div measurable_id
  constructor
  · apply (radialHartreePotential_bubble_sq_domination _ ((mw.pow_const 3).mul mx)
      monopoleRadialBoundConstant_pos.le _ hr).1
    intro y hy
    change |W y^3*X y| ≤ xBound*W y^2
    rw [show W y^3*X y=(W y*X y)*W y^2 by ring,abs_mul,abs_mul,abs_of_nonneg (sq_nonneg (W y))]
    exact mul_le_mul_of_nonneg_right ((mul_le_mul (bubble_abs_le_one y) (monopoleRadialProfile_abs_le hy)
      (abs_nonneg _) zero_le_one).trans_eq (one_mul _)) (sq_nonneg _)
  · apply (radialHartreePotential_bubble_sq_domination _ ((mw.pow_const 2).mul (mx.pow_const 2))
      (sq_nonneg xBound) _ hr).1
    intro y hy
    change |W y^2*X y^2| ≤ xBound^2*W y^2
    rw [abs_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)),mul_comm]
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (monopoleRadialProfile_abs_le hy) 2

private theorem second_row {T : ℝ → ℝ}
    (mT : MemLp (fun y => weightedGreenDecay y*(y*T y)) 2 halfLineMeasure)
    {r : ℝ} (hr : 0 < r) : rowIntegrable r (fun y => W y^3*T y) := by
  have h := nonlocalApply_integrable_of_weighted_memLp (fun y => y*T y) mT hr.le
  let c := 8*Real.pi*hartreeKappa*W r^3
  have cp : c ≠ 0 := by dsimp [c,W,bubble,hartreeKappa]; positivity
  apply (h.const_mul c⁻¹).congr
  filter_upwards with y
  unfold hartreeKernel hartreeRadialLog
  change c⁻¹*(8*Real.pi*hartreeKappa*W r^3*W y^3*Real.log ((r+y)/|r-y|)*(y*T y)) = _
  have ee : 8*Real.pi*hartreeKappa*W r^3*W y^3*Real.log ((r+y)/|r-y|)*(y*T y) =
      c*(y*Real.log ((r+y)/|r-y|)*(W y^3*T y)) := by dsimp [c]; ring
  rw [ee,inv_mul_cancel_left₀ cp]

private theorem true_P₁ {r : ℝ} (hr : 0 < r) : P₁ W X r = 1+4*radialHartreePotential f₁ r := by
  have h := (pot_scale (first_rows hr).1 4).2
  have e : linearDensity W X = k 4*f₁ := by
    funext y
    change 4*W y^3*X y=4*(W y^3*X y)
    ring
  change 1+radialHartreePotential (linearDensity W X) r=_
  rw [e,h]

private theorem true_P₂ {T : ℝ → ℝ}
    (mT : MemLp (fun y => weightedGreenDecay y*(y*T y)) 2 halfLineMeasure)
    {r : ℝ} (hr : 0 < r) : P₂ W X T r =
      4*radialHartreePotential (fun y => W y^3*T y) r+6*radialHartreePotential f₂ r := by
  obtain ⟨i4,e4⟩ := pot_scale (second_row mT hr) 4
  obtain ⟨i6,e6⟩ := pot_scale (first_rows hr).2 6
  have e : quadraticDensity W X T = k 4*(fun y => W y^3*T y) + k 6*f₂ := by
    funext y
    change 4*W y^3*T y+6*W y^2*X y^2 = 4*(W y^3*T y)+6*(W y^2*X y^2)
    ring
  unfold P₂
  rw [e,(pot_add i4 i6).2,e4,e6]

private theorem certified_X (r : ℝ) (hr : 0 < r) :
    DifferentiableAt ℝ monopoleProfile r ∧ DifferentiableAt ℝ (deriv monopoleProfile) r ∧
      hPlusApply monopoleProfile r=r*W r^3 :=
  monopole_first_correction_certified.2.2.2.1 r hr

private theorem actual_X_row {r : ℝ} (hr : 0 < r) :
    radialLaplacian X r = -9*W r^4*X r-P₁ W X r*W r^3 := by
  have h := (certified_X r hr).2.2
  have hV : potential r = 3*W r^4 := by
    unfold potential
    rw [show W r^4=(W r^2)^2 by ring,bubble_sq,inv_pow]
    ring
  have d (t : ℝ) (ht : 0 < t) := (certified_X t ht).1
  rw [hPlusApply,hV,nonlocal_conjugate monopoleProfile hr] at h
  change -deriv (deriv monopoleProfile) r-3*(3*W r^4)*monopoleProfile r-
    4*r*W r^3*radialHartreePotential f₁ r=r*W r^3 at h
  change radialLaplacian (fun t => monopoleProfile t/t) r = _
  rw [radialLaplacian_div_radius monopoleProfile d hr (certified_X r hr).2.1,
    true_P₁ hr]
  change deriv (deriv monopoleProfile) r/r = -9*W r^4*(monopoleProfile r/r)-_
  field_simp
  linarith only [h]

theorem stationary_core_of_second {T : ℝ → ℝ}
    (mT : MemLp (fun y => weightedGreenDecay y*(y*T y)) 2 halfLineMeasure)
    (ht : ∀ r, 0 < r → DifferentiableAt ℝ T r ∧ DifferentiableAt ℝ (deriv T) r ∧
      -radialLaplacian T r-9*W r^4*T r-
        4*W r^3*radialHartreePotential (fun y => W y^3*T y) r=QuadraticSecondSource.source r) :
    StationaryCore W X T := by
  have bd := contDiff_infty_iff_deriv.mp bubble_contDiff_infty
  have d (t : ℝ) (h : 0 < t) := (certified_X t h).1
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro t h
    exact ⟨bd.1 t,(div_radius_hasDerivAt monopoleProfile h (d t h)).differentiableAt,(ht t h).1⟩
  · intro t h
    exact ⟨(contDiff_infty_iff_deriv.mp bd.2).1 t,
      (div_radius_second_hasDerivAt monopoleProfile d h (certified_X t h).2.1).differentiableAt,
      (ht t h).2.1⟩
  · intro r hr
    have h := bubble_radialHartree_stationary hr
    rw [radialHartreeNonlinearity,radialHartreePotential_bubble_four hr] at h
    change radialLaplacian W r = -3*W r^5
    nlinarith only [h]
  · exact fun _ hr => actual_X_row hr
  · intro r hr
    change radialLaplacian T r = _
    have h := (ht r hr).2.2
    unfold QuadraticSecondSource.source at h
    rw [true_P₁ hr,true_P₂ mT hr]
    change radialLaplacian T r = -9*W r^4*T r-9*W r^3*X r^2-
      (4*radialHartreePotential (fun y => W y^3*T y) r+6*radialHartreePotential f₂ r)*W r^3-
      3*(1+4*radialHartreePotential f₁ r)*W r^2*X r
    nlinarith only [h]

/-- A regular second profile satisfying all three actual stationary rows
with the original fixed monopole, including the nonlocal quadratic row. -/
theorem exists_stationary_core :
    ∃ (T : ℝ → ℝ) (C : ℝ), 0 ≤ C ∧ ContinuousOn T (Ici 0) ∧
      (∀ r, 1 ≤ r → |T r| ≤ sourceBound*Real.log (1+r^2)/2+C) ∧ StationaryCore bubble monopoleRadialProfile T := by
  obtain ⟨T,C,hC,cT,mT,far,ht⟩ := exists_regular_second_correction
  exact ⟨T,C,hC,cT,far,stationary_core_of_second mT ht⟩

/-- The differentiated static residual estimate now uses the constructed
profiles and has no elliptic equation or Fredholm invertibility premise. -/
theorem exists_actual_static_error :
    ∃ T : ℝ → ℝ, ContinuousOn T (Ici 0) ∧
      ∀ (v : ℝ → ℂ) (m C r : ℝ), 0 < r → 0 ≤ C → |m| ≤ decay r →
        firstOrder W r ≤ C*decay r → firstOrder X r ≤ C → firstOrder T r ≤ C →
        Bound r (P₁ W X) (C^2) → Bound r (P₂ W X T) (C^2) →
        DifferentiableAt ℝ (radialHartreePotential (fun y => ‖v y‖^4) - series W X T m) r →
        let V := radialHartreePotential (fun y => ‖v y‖^4)
        firstOrder (QuadraticStaticCore.source W X T V m) r ≤
          |m|^3*(100*C^5)*decay r + firstOrder (V-series W X T m) r*(3*C*decay r)^3 := by
  obtain ⟨T,_,_,ct,_,h⟩ := exists_stationary_core
  exact ⟨T,ct,fun v m C _ hr hC => true_static_core_source W X T v m C hr hC h⟩

#print axioms exists_stationary_core
#print axioms exists_actual_static_error
end HBL.TypeIIDynamicSelection.QuadraticStationaryClosure
