import HBL.TypeIIDynamicSelection.QuadraticCoordinateSource

/-! Dirichlet trace and canonical primitive of the actual differentiated Hartree source. -/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace HBL.TypeIIDynamicSelection.QuadraticSourcePrimitive
open HBL.Modulation.Monopole HBL.Modulation.AffineTail
open TerminalMassRigidity QuadraticTypeII QuadraticWeakLimit RadialWeakNonlinearity
open QuadraticPhysicalForcing QuadraticPhysicalPotential QuadraticEnergyForcing QuadraticCoordinateSource
private abbrev N (q : RayL2) := complexRadialHartreeNonlinearity (rayField q)
private abbrev μ : Measure ℝ := volume.restrict (Ioi 0)

theorem primitive_jet (q : RayL2) : ∀ᵐ r ∂μ, HasDerivAt (energyPrimitive q) (q r) r := by
  have h := LocallyIntegrable.ae_hasDerivAt_integral ((Lp.memLp q).locallyIntegrable (by norm_num))
  filter_upwards [ae_restrict_of_ae (s:=Ioi (0:ℝ)) h,ae_restrict_mem (μ:=volume)
    (measurableSet_Ioi (a:=(0:ℝ)))] with r hr hp
  apply (hr 0).congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds (show 0<r from hp)] with y hy
  exact (intervalIntegral.integral_of_le hy.le).symm

theorem primitive_AC (q : RayL2) {a b : ℝ} (ha : 0≤a) (hab : a≤b) :
    AbsolutelyContinuousOnInterval (energyPrimitive q) a b := by
  have I : IntervalIntegrable (fun y => q y) volume 0 b :=
    (((Lp.memLp q).locallyIntegrable (by norm_num)).integrableOn_isCompact isCompact_uIcc).intervalIntegrable
  have scalar (L : ℂ →L[ℝ] ℝ) : AbsolutelyContinuousOnInterval (fun y => L (energyPrimitive q y)) a b := by
    have hI : IntervalIntegrable (fun y => L (q y)) volume 0 b := ⟨L.integrable_comp I.1,L.integrable_comp I.2⟩
    apply (hI.absolutelyContinuousOnInterval_intervalIntegral (c:=0) (by simp)).mono
      (c:=a) (d:=b) (by rw [uIcc_of_le hab,uIcc_of_le (ha.trans hab)]; exact Icc_subset_Icc_left ha) |>.congr
    intro y hy
    have Iy : IntervalIntegrable (fun z => q z) volume 0 y :=
      (((Lp.memLp q).locallyIntegrable (by norm_num)).integrableOn_isCompact isCompact_uIcc).intervalIntegrable
    dsimp only
    rw [L.intervalIntegral_comp_comm Iy,intervalIntegral.integral_of_le (ha.trans (uIcc_of_le hab ▸ hy).1)]
    rfl
  have aR := Complex.ofRealCLM.lipschitzWith.comp_absolutelyContinuousOnInterval (scalar Complex.reCLM)
  have aI := Complex.ofRealCLM.lipschitzWith.comp_absolutelyContinuousOnInterval (scalar Complex.imCLM)
  apply (aR.fun_add (aI.const_smul Complex.I)).congr
  intro y _
  change ((energyPrimitive q y).re : ℂ)+Complex.I*((energyPrimitive q y).im : ℂ)=_
  rw [mul_comm,Complex.re_add_im]

private theorem source_trace {q : RayL2} {M U : ℝ} (hM : 0<M) (hU : 0<U)
    (hq : ‖q‖≤M) (hu : ∀r, 0<r → ‖rayField q r‖≤U) :
    Tendsto (fun r : ℝ => r • N q r) (𝓝[>] 0) (𝓝 0) := by
  let K := |2*Real.pi*hartreeKappa| * (2*rowMass+8)*M^2*U^2
  have hK : 0≤K := by dsimp [K]; positivity [rowMass_nonneg]
  have hb {r : ℝ} (hr : 0<r) : ‖N q r‖≤K*U^3 := by
    have hp := full_potential_sup_bound hM hU hq hu hr
    unfold N complexRadialHartreeNonlinearity
    simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs,abs_pow,abs_norm]
    calc
      _ = |radialHartreePotential (fun y => ‖rayField q y‖^4) r| * ‖rayField q r‖^3 := by ring
      _ ≤ _ := mul_le_mul hp (pow_le_pow_left₀ (norm_nonneg _) (hu r hr) _) (by positivity) hK
  apply squeeze_zero_norm' (a:=fun r : ℝ => r*(K*U^3))
  · filter_upwards [self_mem_nhdsWithin] with r hr
    rw [norm_smul,Real.norm_of_nonneg (show 0<r from hr).le]
    exact mul_le_mul_of_nonneg_left (hb hr) (show 0<r from hr).le
  · simpa using ((tendsto_id.mono_left nhdsWithin_le_nhds).mul_const (K*U^3) :
      Tendsto (fun r : ℝ => r*(K*U^3)) (𝓝[>] 0) _)

/-- The differentiated radial source has exactly the same zero-trace
primitive as the nonlinear row of the original equation. -/
theorem source_primitive {q : RayL2} {M U : ℝ} (hM : 0<M) (hU : 0<U)
    (hq : ‖q‖≤M) (hu : ∀r, 0<r → ‖rayField q r‖≤U) (r : ℝ) :
    energyPrimitive (source q) r = r • N q r := by
  let v := source q
  let D := fun y : ℝ => y • N q y - energyPrimitive v y
  have zero : ∀ᵐ y ∂μ, HasDerivAt D 0 y := by
    filter_upwards [primitive_jet v,ae_force_differentiable hM hU hq hu,
      ae_restrict_of_ae (s:=Ioi (0:ℝ)) (source_eq_coordinate hM hU hq hu),ae_restrict_mem (μ:=volume)
        (measurableSet_Ioi (a:=(0:ℝ)))] with y hp hn hs hr
    rw [indicator_of_mem hr] at hs
    have h := ((hasDerivAt_id y).smul hn.hasDerivAt)
    have he : v y = _ := hs.trans h.deriv
    apply (h.sub hp).congr_deriv
    rw [he,sub_self]
  have same {a b : ℝ} (ha : 0<a) (hab : a≤b) : D a = D b := by
    have ac := (contDiffOn_id (𝕜:=ℝ) (n:=1) (s:=uIcc a b)).absolutelyContinuousOnInterval
    have acD : AbsolutelyContinuousOnInterval D a b :=
      (ac.fun_smul (physical_forcing_locally_AC hM hU hq hu ha hab)).sub (primitive_AC _ ha.le hab)
    have z := (ae_restrict_iff' measurableSet_Ioi).mp zero
    obtain ⟨c,hc⟩ := acD.const_of_ae_hasDerivAt_zero (by
      filter_upwards [z] with y hy hI using hy (ha.trans_le (uIcc_of_le hab ▸ hI).1))
    exact (hc _ (left_mem_uIcc)).trans (hc _ right_mem_uIcc).symm
  have cst {y : ℝ} (hy : 0<y) : D y = D 1 := by
    rcases le_total y 1 with h|h
    · exact same hy h
    · exact (same zero_lt_one h).symm
  have dlim : Tendsto D (𝓝[>] 0) (𝓝 0) := by
    have ep := (continuous_primitive v).continuousAt.tendsto.mono_left
      (nhdsWithin_le_nhds (a:= (0:ℝ)) (s:=Ioi 0))
    simpa [D,energyPrimitive] using (source_trace hM hU hq hu).sub ep
  have c0 : D 1=0 := tendsto_nhds_unique tendsto_const_nhds (dlim.congr' (by
    filter_upwards [self_mem_nhdsWithin] with y hy using cst hy))
  by_cases hr : 0<r
  · exact (sub_eq_zero.mp ((cst hr).trans c0)).symm
  · simp [N,complexRadialHartreeNonlinearity,rayField,energyPrimitive,Ioc_eq_empty_of_le (le_of_not_gt hr)]

#print axioms source_primitive
end HBL.TypeIIDynamicSelection.QuadraticSourcePrimitive
