import HBL.TypeIIDynamicSelection.QuadraticDirichletLaw
import HBL.TypeIIDynamicSelection.QuadraticPrimitivePairing

/-! The evolution of the radial energy coordinate up to the reflecting endpoint. -/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff InnerProductSpace ENNReal
namespace HBL.TypeIIDynamicSelection.QuadraticNeumannLaw
open HBL.Modulation.Monopole
open TerminalMassRigidity QuadraticTypeII QuadraticWeakLimit QuadraticRadialMorrey
open QuadraticDirichletLaw QuadraticPrimitivePairing QuadraticSourcePrimitive QuadraticCoordinateSource

def moment (q : RayL2) (η : ℝ → ℝ) := ∫r in Ioi (0:ℝ), q r * (η r : ℂ)

theorem moment_rep {η : ℝ → ℝ} (h : Continuous η) (hc : HasCompactSupport η) :
    ∃ v : RayL2, ∀ q : RayL2, moment q η = ⟪v,q⟫_ℂ := by
  let f := fun x => (η x : ℂ)
  have mf : MemLp f 2 volume := (Complex.continuous_ofReal.comp h).memLp_of_hasCompactSupport
    (hc.comp_left (g:=Complex.ofReal) rfl)
  have m := mf.indicator (measurableSet_Ioi (a:=(0:ℝ))).nullMeasurableSet
  refine ⟨m.toLp _,?_⟩
  intro q
  rw [moment,L2.inner_def,← integral_indicator measurableSet_Ioi]
  apply integral_congr_ae
  filter_upwards [m.coeFn_toLp] with r hr
  rw [hr]
  by_cases hp : r∈Ioi (0:ℝ)
  · simp [indicator_of_mem hp,f,RCLike.inner_apply]
  · simp [indicator_of_notMem hp]

private theorem response {η : ℝ → ℝ} (hs : ContDiff ℝ ∞ η) (hc : HasCompactSupport η)
    {q : RayL2} {M U : ℝ} (hM : 0<M) (hU : 0<U) (hq : ‖q‖≤M) (hu : ∀r,0<r → ‖rayField q r‖≤U) :
    -(testedRHS (deriv η) q) = Complex.I*(moment q (deriv (deriv η)) + moment (source q) η) := by
  have d := (contDiff_infty_iff_deriv.mp hs).2
  have d₂ := (contDiff_infty_iff_deriv.mp d).2
  have d₃ := (contDiff_infty_iff_deriv.mp d₂).2
  have ib (p : RayL2) {v : ℝ → ℝ} (h : Continuous v) (hv : HasCompactSupport v) :
      Integrable (fun r => energyPrimitive p r*(v r : ℂ)) :=
    ((continuous_primitive p).mul (Complex.continuous_ofReal.comp h)).integrable_of_hasCompactSupport
      (HasCompactSupport.mul_left (hv.comp_left (g:=Complex.ofReal) rfl))
  have he : (fun r : ℝ => energyPrimitive q r * ((deriv (deriv (deriv η)) r : ℝ):ℂ) +
      (r:ℂ)*complexRadialHartreeNonlinearity (rayField q) r*((deriv η r : ℝ):ℂ)) =
      (fun r => energyPrimitive q r*((deriv (deriv (deriv η)) r : ℝ):ℂ)) +
      (fun r => energyPrimitive (source q) r*((deriv η r : ℝ):ℂ)) := by
    funext r
    simp only [Pi.add_apply,source_primitive hM hU hq hu,Complex.real_smul]
  rw [testedRHS,he]
  simp only [Pi.add_def]
  rw [integral_add (ib q d₃.continuous hc.deriv.deriv.deriv) (ib (source q) d.continuous hc.deriv)]
  change -(Complex.I*(testedField (deriv (deriv (deriv η))) q+testedField (deriv η) (source q)))=_
  rw [primitive_parts _ _ d₂ hc.deriv.deriv,primitive_parts _ _ hs hc]
  unfold moment; ring

private theorem bounded_field {q : RayL2} (hf : fieldSupFourth q < ⊤) :
    ∃ U : ℝ, 0<U ∧ ∀r,0<r → ‖rayField q r‖≤U := by
  refine ⟨1+(fieldSupFourth q).toReal,by positivity,?_⟩
  intro r hr
  have h := le_iSup (fun s : Ioi (0:ℝ) => ‖rayField q s‖ₑ^4) (⟨r,hr⟩ : Ioi (0:ℝ))
  have hv := ENNReal.toReal_mono hf.ne h
  change (‖rayField q r‖ₑ^4).toReal ≤ (fieldSupFourth q).toReal at hv
  rw [ENNReal.toReal_pow,toReal_enorm] at hv
  by_cases h1 : ‖rayField q r‖≤1
  · linarith [ENNReal.toReal_nonneg (a:=fieldSupFourth q)]
  · linarith [le_self_pow₀ (le_of_not_ge h1) (by decide : (4:ℕ)≠0)]

theorem neumann_increment {Q : ℝ → RayL2} {t₀ T M a b : ℝ}
    (hM : 0<M) (henergy : ∀t∈Ioo t₀ T, ‖Q t‖≤M) (hS : localStrichartz Q t₀ T)
    (hsol : satisfiesHartree Q t₀ T) (hw : ∀w : RayL2, ContinuousOn (fun t => ⟪w,Q t⟫_ℂ) (Ioo t₀ T))
    (ha : t₀<a) (hab : a≤b) (hb : b<T) (η : ℝ → ℝ)
    (hs : ContDiff ℝ ∞ η) (hc : HasCompactSupport η) (h0 : deriv η 0=0) :
    moment (Q b) η - moment (Q a) η = ∫t in a..b,
      Complex.I*(moment (Q t) (deriv (deriv η)) + moment (source (Q t)) η) := by
  rcases hab.eq_or_lt with rfl | hab
  · simp
  have incl : Icc a b ⊆ Ioo t₀ T := fun t ht => ⟨ha.trans_le ht.1,ht.2.trans_lt hb⟩
  have d := (contDiff_infty_iff_deriv.mp hs).2
  have d₂ := (contDiff_infty_iff_deriv.mp d).2
  let F := fun t => Complex.I*(moment (Q t) (deriv (deriv η)) + moment (source (Q t)) η)
  have fi : IntegrableOn F (Icc a b) := by
    obtain ⟨v,hv⟩ := moment_rep d₂.continuous hc.deriv.deriv
    obtain ⟨w,hw'⟩ := moment_rep hs.continuous hc
    simp only [F,hv,hw']
    exact (((hw v).mono incl |>.integrableOn_Icc).add ((innerSL ℂ w).integrable_comp
      (local_coordinate_source_integrable hM henergy hS ha hab hb (fun w => (hw w).mono incl)))).const_mul _
  have good := ae_lt_top' ((hS a b ha hab hb).1.pow_const (1/3:ℝ)) (hS a b ha hab hb).2.ne
  have ae : (fun t => -(testedRHS (deriv η) (Q t))) =ᵐ[volume.restrict (Icc a b)] F := by
    filter_upwards [good,ae_restrict_mem (μ:=volume) (measurableSet_Icc (a:=a) (b:=b))] with t hg ht
    have en := henergy t (incl ht)
    obtain ⟨U,hU,hu⟩ := bounded_field ((fieldSupFourth_bound hM en).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hg))
    exact response hs hc hM hU en hu
  have i := (intervalIntegrable_iff_integrableOn_Icc_of_le hab.le).mpr (fi.congr ae.symm)
  have jd (t : ℝ) (ht : t∈uIcc a b) : HasDerivAt (fun s => moment (Q s) η) (-(testedRHS (deriv η) (Q t))) t := by
    apply (zero_trace_test hsol hw (deriv η) d hc.deriv h0 (incl (uIcc_of_le hab.le ▸ ht))).neg.congr_of_eventuallyEq
    filter_upwards with y
    simp [primitive_parts _ _ hs hc,moment]
  rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt jd i]
  apply intervalIntegral.integral_congr_ae_restrict
  rw [uIoc_of_le hab.le]
  exact ae_restrict_of_ae_restrict_of_subset Ioc_subset_Icc_self ae

#print axioms neumann_increment
end HBL.TypeIIDynamicSelection.QuadraticNeumannLaw
