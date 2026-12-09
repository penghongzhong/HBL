import HBL.TypeIIDynamicSelection.GroundEnergyConservation
import HBL.TypeIIDynamicSelection.GroundFrozenResidual
import HBL.TypeIIDynamicSelection.QuadraticGalerkinGroundCutoff

/-! A rank-independent physical time interval of nonlinear stability of the
stationary ground state for the actual canonical Hartree Galerkin evolutions. -/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace HBL.TypeIIDynamicSelection.StationaryGalerkinSlab
open TerminalMassRigidity QuadraticTypeII QuadraticWeakLimit QuadraticCriticalDilation
open QuadraticGalerkinFlow QuadraticGalerkinHierarchy QuadraticGalerkinSequence QuadraticGalerkinGroundCutoff
open CompactHartreeHessian GroundRelativeEnergy GroundEnergyConservation GroundFrozenResidual
open FrozenMassSlab CriticalHartreeEnvelope GalerkinMassErrorWork

private theorem last_level {f : ℝ→ℝ} (hf : Continuous f) {s T b : ℝ} (hst : s≤T)
    (hT : f T<b) (hs : b≤f s) :
    ∃ u∈Icc s T, f u=b ∧ ∀ v∈Icc u T, f v≤b := by
  let S := Icc s T ∩ f ⁻¹' ({b} : Set ℝ)
  obtain ⟨x,hx,eq⟩ := intermediate_value_Icc' hst hf.continuousOn ⟨hT.le,hs⟩
  have comp : IsCompact S := isCompact_Icc.inter_right ((isClosed_singleton (x:=b)).preimage hf)
  obtain ⟨u,hu⟩ := comp.exists_isGreatest ⟨x,hx,eq⟩
  refine ⟨u,hu.1.1,hu.1.2,fun v hv => ?_⟩
  by_contra! h
  obtain ⟨w,hw,eqw⟩ := intermediate_value_Icc' hv.2 hf.continuousOn ⟨hT.le,h.le⟩
  have wu := hu.2 (show w∈S from ⟨⟨hu.1.1.1.trans (hv.1.trans hw.1),hw.2⟩,eqw⟩)
  have vu := hw.1.trans wu
  exact h.ne' ((congrArg f (le_antisymm vu hv.1)).trans hu.1.2)

theorem split_ball (x a w : RayL2) {R : ℝ} (hr : 0≤R) :
    localMass (x-w) R≤2*(∫ r in (0:ℝ)..R, ‖energyPrimitive x r-energyPrimitive a r‖^2)+
      2*R^2*‖a-w‖^2 := by
  let E := ‖a-w‖
  let F := fun r => ‖energyPrimitive x r-energyPrimitive a r‖^2
  have cf : Continuous F := ((continuous_primitive x).sub (continuous_primitive a)).norm.pow 2
  have c1 := (continuous_primitive (x-w)).norm.pow 2
  have cb : Continuous (fun r => 2*F r+2*R*E^2) := (continuous_const.mul cf).add continuous_const
  have B : ∀ r∈Icc 0 R, ‖energyPrimitive (x-w) r‖^2≤2*F r+2*R*E^2 := by
    intro r h
    have cr := (primitive_estimate (a-w) r).trans (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt h.2) (norm_nonneg _))
    have htri := norm_add_le (energyPrimitive x r-energyPrimitive a r) (energyPrimitive (a-w) r)
    rw [primitive_sub,sub_add_sub_cancel] at htri
    rw [primitive_sub] at cr ⊢
    have hsq := sq_le_sq₀ (norm_nonneg (energyPrimitive x r-energyPrimitive w r))
      (add_nonneg (norm_nonneg (energyPrimitive x r-energyPrimitive a r)) (norm_nonneg (energyPrimitive a r-energyPrimitive w r)))
    have hsq' := pow_le_pow_left₀ (norm_nonneg (energyPrimitive a r-energyPrimitive w r)) cr 2
    have sqr := Real.sq_sqrt hr
    change ‖_‖^2≤2*‖energyPrimitive x r-energyPrimitive a r‖^2+2*R*E^2
    dsimp only [E]
    rw [mul_pow,sqr] at hsq'
    nlinarith only [hsq.mpr htri,hsq',sq_nonneg (‖energyPrimitive x r-energyPrimitive a r‖-‖energyPrimitive a r-energyPrimitive w r‖)]
  unfold localMass
  rw [←intervalIntegral.integral_of_le hr]
  apply (intervalIntegral.integral_mono_on hr (c1.intervalIntegrable ..) (cb.intervalIntegrable ..) B).trans_eq
  have ci : IntervalIntegrable (fun r : ℝ => 2*F r) volume 0 R := (continuous_const.mul cf).intervalIntegrable ..
  have cj : IntervalIntegrable (fun _ : ℝ => 2*R*E^2) volume 0 R := continuous_const.intervalIntegrable ..
  rw [intervalIntegral.integral_add ci cj,
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const]
  change 2*_+(R-0)*(2*R*E^2)=_
  dsimp only [F,E]
  ring

/-- The same time H works for all accuracies and all dimensions. Every initial
coefficient vector sufficiently close to W stays close on the entire interval. -/
theorem uniform_slab_of_bounds (w : RayL2) (L : ℝ) (hL : 0<L)
    (coercive : ∃ R ρ C : ℝ, 0<R ∧ 0<ρ ∧ 0<C ∧ ∀ g : RayL2, ‖g‖≤ρ →
      ‖g‖^2/4≤relativeAt w g+(L/2)*localMass g R ∧ |relativeAt w g|≤C*‖g‖^2)
    (conserve : ∀ (k : ℕ) (T : ℝ) (z : Fin (count k)→ℂ) (t : ℝ),
      relativeAt w (orbit k T z t-w)=relativeAt w (model (frame k) z-w))
    (force : ∀ {a : RayL2}, ‖a-w‖≤1 → ∀ v : RayL2,
      |residualPair a v|≤(1+forceConstant ‖w‖)*‖a-w‖*‖v‖) :
    ∃ H : ℝ, 0<H ∧ ∀ δ : ℝ, 0<δ → ∃ ξ : ℝ, 0<ξ ∧
    ∀ (k : ℕ) (T : ℝ) (z : Fin (count k)→ℂ), ‖model (frame k) z-w‖<ξ →
      ∀ t∈Icc (T-H) T, ‖orbit k T z t-w‖<δ := by
  obtain ⟨R,ρ,C,hR,hρ,hC,coer⟩ := coercive
  let D := 1+forceConstant ‖w‖
  let M := ‖w‖+1
  let P := forceConstant M
  have ppos (m : ℝ) : 0≤forceConstant m := mul_nonneg (by norm_num) (cost_nonneg _)
  have hD : 0<D := by dsimp [D]; linarith only [ppos ‖w‖]
  have hP : 0≤P := ppos M
  let J := 2*(2*D+4*P)
  have hJ : 0<J := by dsimp [J]; positivity
  let H := 1/(16*(L*J+1))
  have hH : 0<H := by dsimp [H]; positivity
  have htime : L*J*H≤1/16 := by
    dsimp only [H]
    rw [mul_one_div]
    apply (div_le_iff₀ (by positivity)).mpr
    linarith
  refine ⟨H,hH,fun δ hδ => ?_⟩
  let b := min (min ρ (1/2)) δ
  have bp : 0<b := lt_min (lt_min hρ (by norm_num)) hδ
  have bρ : b≤ρ := (min_le_left ..).trans (min_le_left ..)
  have b1 : b≤1/2 := (min_le_left ..).trans (min_le_right ..)
  have bδ : b≤δ := min_le_right .. 
  let K := C+L*R^2+1
  have hK : 0<K := by dsimp [K]; positivity
  let ξ := min (b/2) (b^2/(16*K))
  have hξ : 0<ξ := lt_min (half_pos bp) (by positivity)
  refine ⟨ξ,hξ,fun k T z hinit t ht => ?_⟩
  let A := model (frame k) z
  let e := ‖A-w‖
  let f := fun t => ‖orbit k T z t-w‖
  have fcont : Continuous f := ((orbit_continuous k T z).sub continuous_const).norm
  have start : f T=e := by simp only [f,e,A,orbit_start]
  have eb : e<b := (hinit.trans_le (min_le_left ..)).trans (half_lt_self bp)
  have e1 : e≤1 := by linarith
  have eno : 0≤e := norm_nonneg _
  have Ksmall : K*e^2≤b^2/16 := by
    have he : e≤b^2/(16*K) := hinit.le.trans (min_le_right ..)
    have hmul := (le_div_iff₀ (by positivity : 0<16*K)).mp he
    have ele : e^2≤e := by nlinarith only [mul_nonneg eno (sub_nonneg.mpr e1)]
    nlinarith only [hmul,mul_le_mul_of_nonneg_left ele hK.le]
  have small : (C+L*R^2)*e^2≤b^2/16 := by
    dsimp only [K] at Ksmall
    linarith only [Ksmall,sq_nonneg e]
  apply lt_of_lt_of_le _ bδ
  by_contra! hexit
  obtain ⟨s,hs,eq,tube⟩ := last_level fcont ht.2 (start.trans_lt eb) hexit
  have nearA (v : ℝ) (hv : v∈Icc s T) : ‖orbit k T z v-A‖≤2*b := by
    have q := norm_sub_le_norm_sub_add_norm_sub (orbit k T z v) w A
    rw [norm_sub_rev w A] at q
    change ‖orbit k T z v-A‖≤f v+e at q
    linarith only [q,tube v hv,eb]
  have Mbd : ‖A‖≤M := by
    have u := norm_add_le (A-w) w
    rw [sub_add_cancel] at u
    change ‖A‖≤e+‖w‖ at u
    dsimp [M]
    linarith
  have res (y : Fin (count k)→ℂ) :
      |residualPair A (model (frame k) y)|≤(D*b)*‖model (frame k) y‖ := by
    exact (force e1 _).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left eb.le hD.le) (norm_nonneg _))
  have mb := orbit_frozen_mass_on_ball k T z hs.2 hR.le (show 2*b≤1 by linarith)
    (mul_nonneg hD.le bp.le) Mbd res nearA
  rw [orbit_start] at mb
  have time : T-s≤H := by linarith only [hs.1,ht.1]
  have rate : 2*(D*b*(2*b)+forceConstant M*(2*b)^2)=J*b^2 := by dsimp [J,P]; ring
  rw [rate] at mb
  have mb' := mb.trans (mul_le_mul_of_nonneg_left time (mul_nonneg hJ.le (sq_nonneg b)))
  have ball := split_ball (orbit k T z s) A w hR.le
  have cm := (coer (orbit k T z s-w) (show f s≤ρ from eq.le.trans bρ)).1
  have en := (coer (A-w) (eb.le.trans bρ)).2
  have en' := (le_abs_self _).trans en
  rw [conserve] at cm
  change f s^2/4≤relativeAt w (A-w)+(L/2)*localMass (orbit k T z s-w) R at cm
  change relativeAt w (A-w)≤C*e^2 at en'
  change localMass (orbit k T z s-w) R≤2*_+2*R^2*e^2 at ball
  rw [eq] at cm
  have dyn := mul_le_mul_of_nonneg_right htime (sq_nonneg b)
  have mball := mul_le_mul_of_nonneg_left ball hL.le
  have md := mul_le_mul_of_nonneg_left mb' hL.le
  nlinarith only [cm,en',mball,md,small,dyn,sq_pos_of_pos bp]

theorem uniform_stationary_slab :
    ∃ H : ℝ, 0<H ∧ ∀ δ : ℝ, 0<δ → ∃ ξ : ℝ, 0<ξ ∧
    ∀ (k : ℕ) (T : ℝ) (z : Fin (count k)→ℂ), ‖model (frame k) z-W‖<ξ →
      ∀ t∈Icc (T-H) T, ‖orbit k T z t-W‖<δ := by
  exact uniform_slab_of_bounds W 21 (by norm_num) nonlinear_garding relative_conserved
    (fun ha v => near_ground_residual ha v)

theorem exists_stationary_slab :
    ∃ H : ℝ, 0<H ∧ ∀ δ : ℝ, 0<δ → ∀ᶠ k in atTop,
      ∃ z : Fin (count k)→ℂ, ∀ T : ℝ, ∀ t∈Icc (T-H) T, ‖orbit k T z t-W‖<δ := by
  obtain ⟨H,hH,stable⟩ := uniform_stationary_slab
  refine ⟨H,hH,fun δ hp => ?_⟩
  obtain ⟨ξ,hξ,B⟩ := stable δ hp
  filter_upwards [eventually_approximate_ground (l:=1) zero_lt_one hξ] with k hk
  obtain ⟨z,hz⟩ := hk
  exact ⟨z,fun T => B k T z hz⟩

#print axioms split_ball
#print axioms uniform_slab_of_bounds
#print axioms uniform_stationary_slab
#print axioms exists_stationary_slab
end HBL.TypeIIDynamicSelection.StationaryGalerkinSlab
