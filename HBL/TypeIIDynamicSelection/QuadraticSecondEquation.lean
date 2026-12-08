import HBL.TypeIIDynamicSelection.QuadraticContinuousPotential
import HBL.TypeIIDynamicSelection.QuadraticSecondProfile
import HBL.MonopoleRadialLinearization

/-! A regular radial second correction for the fixed true Hartree
forcing produced by the certified first correction. -/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology RealInnerProductSpace
namespace HBL.TypeIIDynamicSelection.QuadraticSecondEquation
open HBL.Modulation HBL.Modulation.Monopole HBL.Modulation.AffineTail
open HBL.TypeIIDynamicSelection.QuadraticPoissonSeed
open HBL.TypeIIDynamicSelection.QuadraticPoissonEquation
open HBL.TypeIIDynamicSelection.QuadraticSecondSource
open HBL.TypeIIDynamicSelection.QuadraticSecondProfile
open HBL.TypeIIDynamicSelection.QuadraticContinuousPotential

private theorem source_cont (r : ℝ) (hr : 0 < r) : ContinuousAt source r := by
  let W := bubble
  let X := monopoleRadialProfile
  let B := monopoleRadialBoundConstant
  have mw : Measurable W := by change Measurable (fun y : ℝ => (Real.sqrt (1+y^2))⁻¹); fun_prop
  have mx : Measurable X := monopoleProfile_continuous.measurable.div measurable_id
  have cw (y : ℝ) : ContinuousAt W y := by
    dsimp [W,bubble]
    apply ContinuousAt.inv₀ (by fun_prop)
    positivity
  have cx (y : ℝ) (hy : 0 < y) : ContinuousAt X y := monopoleProfile_continuous.continuousAt.div continuousAt_id hy.ne'
  have wpos (y : ℝ) : 0 ≤ W y := by dsimp [W,bubble]; positivity
  have s2 (y : ℝ) : y^2 * W y^2 ≤ 1 := by
    have ee : W y^2=(1+y^2)⁻¹ := by dsimp [W,bubble]; rw [inv_pow,Real.sq_sqrt (by positivity)]
    rw [ee,← div_eq_mul_inv]
    apply (div_le_one (by positivity)).2; linarith
  have c₁ : ContinuousAt (radialHartreePotential (fun y => W y^3*X y)) r := by
    apply true_potential_continuousAt (C:=B) hr ((mw.pow_const _).mul mx) (fun y hy => ((cw y).pow 3).mul (cx y hy))
    intro y hy
    change |y^2*(W y^3*X y)| ≤ B
    rw [abs_mul,abs_mul,abs_pow,abs_pow,abs_of_nonneg hy.le,abs_of_nonneg (wpos y)]
    have j := mul_le_mul (s2 y) (mul_le_mul (bubble_abs_le_one y) (monopoleRadialProfile_abs_le hy)
      (abs_nonneg _) zero_le_one) (mul_nonneg (abs_nonneg _) (abs_nonneg _)) zero_le_one
    change y^2*W y^2*(|W y| * |X y|) ≤ 1*(1*B) at j
    rw [abs_of_nonneg (wpos y)] at j
    nlinarith only [j]
  have c₂ : ContinuousAt (radialHartreePotential (fun y => W y^2*X y^2)) r := by
    apply true_potential_continuousAt (C:=B^2) hr ((mw.pow_const _).mul (mx.pow_const _))
      (fun y hy => ((cw y).pow 2).mul ((cx y hy).pow 2))
    intro y hy
    change |y^2*(W y^2*X y^2)| ≤ B^2
    rw [abs_of_nonneg (mul_nonneg (sq_nonneg _) (mul_nonneg (sq_nonneg _) (sq_nonneg _)))]
    have j := (sq_le_sq₀ (abs_nonneg _) monopoleRadialBoundConstant_pos.le).2 (monopoleRadialProfile_abs_le hy)
    rw [sq_abs] at j
    change X y^2 ≤ B^2 at j
    nlinarith only [mul_le_mul (s2 y) j (sq_nonneg _) zero_le_one]
  exact ((cw r).pow 2).mul (((((continuousAt_const.mul (cw r)).mul c₂).add
    ((continuousAt_const.mul (cx r hr)).mul c₁)).add ((continuousAt_const.mul (cw r)).mul ((cx r hr).pow 2))).add
    (continuousAt_const.mul (cx r hr)))

theorem nonlocal_conjugate (q : ℝ → ℝ) {r : ℝ} (hr : 0 < r) :
    nonlocalApply q r = 4*r*bubble r^3*radialHartreePotential (fun y => bubble y^3*(q y/y)) r := by
  let c := 8*Real.pi*hartreeKappa*bubble r^3
  let f := fun y => y*hartreeRadialLog r y*(bubble y^3*(q y/y))
  have e : (fun y => hartreeKernel r y*q y) =ᵐ[halfLineMeasure] fun y => c*f y := by
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (0:ℝ)))] with y hy
    change 0 < y at hy
    unfold hartreeKernel c f hartreeRadialLog
    field_simp [hy.ne']
  unfold nonlocalApply
  rw [integral_congr_ae e,integral_const_mul]
  unfold radialHartreePotential c f
  field_simp [hr.ne']
  ring

/-- On every positive radius the actual radial Laplacian and the actual
Hartree potential solve the prescribed second stationary equation. The
same regular profile has a finite limit at the origin and grows at most
logarithmically at infinity. -/
theorem exists_second_correction :
    ∃ (T : ℝ → ℝ) (T₀ C : ℝ), 0 ≤ C ∧ MemLp (fun y => weightedGreenDecay y*(y*T y)) 2 halfLineMeasure ∧ Tendsto T (𝓝[>] (0:ℝ)) (𝓝 T₀) ∧
      (∀ r, 1 ≤ r → |T r| ≤ sourceBound*Real.log (1+r^2)/2+C) ∧
      (∀ r, 0 < r → DifferentiableAt ℝ T r ∧ DifferentiableAt ℝ (deriv T) r ∧
        -radialLaplacian T r - 9*bubble r^4*T r -
          4*bubble r^3*radialHartreePotential (fun y => bubble y^3*T y) r = source r) := by
  obtain ⟨q,k,C,hC,q0,cq,mq,iq,hq,_,hfar⟩ := exists_real_second_green_profile
  let H := rhs q
  have hcH : Continuous H := by
    change Continuous ((fun r : ℝ => 9*weightedGreenDecay r^2*q r)+nonlocalApply q)
    exact (((weightedGreenDecay_continuous.pow 2).const_mul 9).mul cq).add
      (nonlocalApply_continuous_of_weighted_memLp q mq)
  have eq : q = fun r => seed source r+k*r+halfLineMinGreen H r := funext hq
  have d0 (r : ℝ) (hr : 0 < r) := seed_ode sourceBound_nonneg source_measurable (fun _ hz => source_bound hz) source_cont hr
  have d (r : ℝ) (hr : 0 < r) : HasDerivAt q (deriv (seed source) r+k+deriv (halfLineMinGreen H) r) r := by
    rw [eq]
    have h1 := ((d0 r hr).1.hasDerivAt.add ((hasDerivAt_id r).const_mul k)).add
      (halfLineMinGreen_hasDerivAt hcH iq hr).differentiableAt.hasDerivAt
    change HasDerivAt ((seed source+(fun y : ℝ => k*y))+halfLineMinGreen H) _ _
    simpa only [id_eq,mul_one] using h1
  have dd (r : ℝ) (hr : 0 < r) : HasDerivAt (deriv q) (-r*source r-H r) r := by
    have ee : deriv q =ᶠ[𝓝 r] fun y => deriv (seed source) y+k+deriv (halfLineMinGreen H) y := by
      filter_upwards [Ioi_mem_nhds hr] with y hy using (d y hy).deriv
    apply (((d0 r hr).2.add_const k).add (halfLineMinGreen_second_hasDerivAt hcH iq hr)).congr_of_eventuallyEq ee |>.congr_deriv
    ring
  have originG : Tendsto (fun r => halfLineMinGreen H r/r) (𝓝[>] (0:ℝ)) (𝓝 (halfLineGreenTail H 0)) := by
    have h := hasDerivWithinAt_iff_tendsto_slope.mp (halfLineMinGreen_hasDerivWithinAt_zero hcH iq)
    rw [Ici_sdiff_left] at h
    apply h.congr'
    filter_upwards with r
    simp [slope_def_field,halfLineMinGreen_zero]
  have origS : Tendsto (fun r : ℝ => seed source r/r) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    apply squeeze_zero' (g:=fun r : ℝ => sourceBound*Real.log (1+r^2)/2) (.of_forall fun _ => norm_nonneg _)
      (by filter_upwards [self_mem_nhdsWithin] with r hr; rw [Real.norm_eq_abs]; exact concrete_second_fredholm.1 r hr)
    have c : ContinuousAt (fun r : ℝ => sourceBound*Real.log (1+r^2)/2) 0 := by fun_prop (disch := norm_num)
    simpa using c.tendsto.mono_left nhdsWithin_le_nhds
  refine ⟨fun r => q r/r,k+halfLineGreenTail H 0,|k|+C,add_nonneg (abs_nonneg _) hC,?_,?_,?_,?_⟩
  · apply (memLp_congr_ae _).mp mq
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (0:ℝ)))] with r hr
    change weightedGreenDecay r*q r = weightedGreenDecay r*(r*(q r/r))
    change 0 < r at hr
    field_simp [hr.ne']
  · have h := (origS.add (tendsto_const_nhds (x:=k))).add originG
    simp only [zero_add] at h
    apply h.congr'
    filter_upwards [self_mem_nhdsWithin] with r hr
    rw [eq]
    change 0 < r at hr
    field_simp
  · intro r hr
    have h := hfar r (by linarith)
    have h' : C/r ≤ C := (div_le_self hC hr)
    linarith
  · intro r hr
    have h1 := div_radius_hasDerivAt q hr (d r hr).differentiableAt
    have h2 := div_radius_second_hasDerivAt q (fun t ht => (d t ht).differentiableAt) hr (dd r hr).differentiableAt
    refine ⟨h1.differentiableAt,h2.differentiableAt,?_⟩
    rw [radialLaplacian_div_radius q (fun t ht => (d t ht).differentiableAt) hr (dd r hr).differentiableAt,(dd r hr).deriv]
    change -((-r*source r-(9*weightedGreenDecay r^2*q r+nonlocalApply q r))/r) - _ - _ = _
    rw [nonlocal_conjugate q hr]
    have hW : weightedGreenDecay r^2=bubble r^4 := by
      rw [show bubble r^4=(bubble r^2)^2 by ring,bubble_sq]; rfl
    rw [hW]
    field_simp
    ring

/-- The same positive-radius correction with its regular value assigned
at radius zero. The normalization is unchanged in all Hartree rows. -/
theorem exists_regular_second_correction :
    ∃ (T : ℝ → ℝ) (C : ℝ), 0 ≤ C ∧ ContinuousOn T (Ici 0) ∧ MemLp (fun y => weightedGreenDecay y*(y*T y)) 2 halfLineMeasure ∧
      (∀ r, 1 ≤ r → |T r| ≤ sourceBound*Real.log (1+r^2)/2+C) ∧
      (∀ r, 0 < r → DifferentiableAt ℝ T r ∧ DifferentiableAt ℝ (deriv T) r ∧
        -radialLaplacian T r - 9*bubble r^4*T r -
          4*bubble r^3*radialHartreePotential (fun y => bubble y^3*T y) r = source r) := by
  obtain ⟨T,z,C,hC,mT,hz,hb,hd⟩ := exists_second_correction
  let S := Function.update T 0 z
  have eqS {r : ℝ} (hr : 0 < r) : S =ᶠ[𝓝 r] T := by
    filter_upwards [Ioi_mem_nhds hr] with t ht using Function.update_of_ne ht.ne' _ _
  have derS {r : ℝ} (hr : 0 < r) : deriv S =ᶠ[𝓝 r] deriv T := by
    filter_upwards [Ioi_mem_nhds hr] with t ht using (eqS ht).deriv_eq
  have pot (r : ℝ) : radialHartreePotential (fun y => bubble y^3*S y) r =
      radialHartreePotential (fun y => bubble y^3*T y) r := by
    unfold radialHartreePotential
    congr 1
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (0:ℝ)))] with y hy
    rw [(eqS hy).eq_of_nhds]
  refine ⟨S,C,hC,?_,?_,fun r hr => (eqS (by linarith : 0 < r)).eq_of_nhds ▸ hb r hr,?_⟩
  · rw [show S=Function.update T 0 z by rfl,continuousOn_update_iff,Ici_sdiff_left]
    exact ⟨fun r hr => (hd r hr).1.continuousAt.continuousWithinAt,fun _ => hz⟩
  · apply (memLp_congr_ae _).mp mT
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (0:ℝ)))] with r hr
    rw [(eqS hr).eq_of_nhds]
  · intro r hr
    obtain ⟨ds,dds,h⟩ := hd r hr
    refine ⟨ds.congr_of_eventuallyEq (eqS hr),dds.congr_of_eventuallyEq (derS hr),?_⟩
    rw [pot,(eqS hr).eq_of_nhds]
    simpa only [radialLaplacian,(derS hr).deriv_eq,(eqS hr).deriv_eq] using h

#print axioms exists_second_correction
#print axioms exists_regular_second_correction
end HBL.TypeIIDynamicSelection.QuadraticSecondEquation
