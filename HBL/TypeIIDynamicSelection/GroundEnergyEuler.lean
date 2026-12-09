import HBL.TypeIIDynamicSelection.StationaryCheckpointBand
import HBL.TypeIIDynamicSelection.RadialTailDuality
import HBL.TypeIIDynamicSelection.MovingHartreeWork

/-! The exact Euler identity for each scaled stationary bubble, tested
against every vector of the radial energy space. -/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology InnerProductSpace
namespace HBL.TypeIIDynamicSelection.GroundEnergyEuler
open HBL.Modulation HBL.Modulation.Monopole HBL.Modulation.AffineTail
open TerminalMassRigidity QuadraticTypeII QuadraticWeakLimit QuadraticBubbleCoordinate
open QuadraticSourcePrimitive RadialHartreePotentialEnergy MovingHartreeWork StationaryCheckpointBand

private def J (l r : ℝ) := Real.sqrt l*bubbleRadialEnergyDerivative (l*r)
private def N (l r : ℝ) := l^2*Real.sqrt l*(3*bubble (l*r)^5)
private def k (l r : ℝ) := r*N l r

private theorem jet {l : ℝ} (hl : 0<l) :
    ∀ᵐ r : ℝ ∂rayMeasure, ground hl r=(J l r:ℂ) := by
  filter_upwards [primitive_jet (ground hl),ae_restrict_mem (μ:=volume) (measurableSet_Ioi (a:=(0:ℝ)))] with r h hr
  have near : energyPrimitive (ground hl) =ᶠ[𝓝 r] fun x => ((Real.sqrt l/l*radialU bubble (l*x):ℝ):ℂ) := by
    filter_upwards [Ioi_mem_nhds (show 0<r from hr)] with x hx
    rw [ground_primitive hl hx]
    congr 1
    unfold bubbleMassField radialU
    field_simp
  have hd := (((radialU_bubble_hasDerivAt_closed (l*r)).comp r ((hasDerivAt_id r).const_mul l)).const_mul (Real.sqrt l/l)).ofReal_comp
  have eq := h.unique (hd.congr_of_eventuallyEq near)
  convert eq using 1
  unfold J
  push_cast
  field_simp [show (l:ℂ)≠0 by exact_mod_cast hl.ne']

private theorem tail {l s : ℝ} (hl : 0<l) (hs : 0<s) :
    IntegrableOn (k l) (Ioi s) ∧ (∫r in Ioi s, k l r)=J l s := by
  have hd (r : ℝ) : HasDerivAt (fun x => -J l x) (k l r) r := by
    apply ((((bubbleRadialEnergyDerivative_hasDerivAt_closed (l*r)).comp r
      ((hasDerivAt_id r).const_mul l)).const_mul (Real.sqrt l)).neg).congr_deriv
    simp only [mul_one,resonanceMinusSecondDerivative,k,N,bubble,inv_pow]
    ring
  have ht : Tendsto (fun r : ℝ => 1+(l*r)^2) atTop atTop :=
    tendsto_const_nhds.add_atTop ((tendsto_pow_atTop (by norm_num : 2≠0)).comp
      (tendsto_id.const_mul_atTop hl))
  have hzero : Tendsto (fun r => -J l r) atTop (𝓝 0) := by
    have e := ((tendsto_pow_atTop (by norm_num : 3≠0)).comp
      (Real.tendsto_sqrt_atTop.comp ht)).inv_tendsto_atTop
    simpa [J,bubbleRadialEnergyDerivative] using (e.const_mul (Real.sqrt l)).neg
  have hp (r : ℝ) (hr : r∈Ioi s) : 0≤k l r := by
    have := hs.trans (show s<r from hr)
    unfold k N bubble
    positivity
  refine ⟨integrableOn_Ioi_deriv_of_nonneg' (fun r _ => hd r) hp hzero,?_⟩
  simpa only [zero_sub,neg_neg] using integral_Ioi_of_hasDerivAt_of_nonneg' (fun r _ => hd r) hp hzero

private theorem physical_force {l r : ℝ} (hl : 0<l) (hr : 0<r) :
    complexRadialHartreeNonlinearity (rayField (ground hl)) r = (N l r:ℂ) := by
  have hV : radialHartreePotential (fun y => ‖rayField (ground hl) y‖^4) r =
      radialHartreePotential (fun y => ‖physical l y‖^4) r := by
    unfold radialHartreePotential
    congr 1
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioi (a:=(0:ℝ)))] with y hy
    rw [physical_eq_rayField hl hy]
  have hN : complexRadialHartreeNonlinearity (rayField (ground hl)) r =
      complexRadialHartreeNonlinearity (physical l) r := by
    unfold complexRadialHartreeNonlinearity
    rw [hV,physical_eq_rayField hl hr]
  rw [hN,physical,actual_Hartree_critical_scaled_nonlinearity l r hl,
    complexRadialHartreeNonlinearity_ofReal,radialHartreeNonlinearity,radialHartreePotential_bubble_four (mul_pos hl hr)]
  unfold N
  push_cast
  ring

private theorem inner_real (s : ℝ) (z : ℂ) : ⟪(s:ℂ),z⟫_ℝ=s*z.re := by
  rw [real_inner_eq_re_inner ℂ,RCLike.inner_apply]
  simp [mul_comm]

/-- Cancellation of the full first variation. Each energy test may have
infinite physical mass, as does the stationary reference itself. -/
theorem stationary_pair {l : ℝ} (hl : 0<l) (q : RayL2) :
    work (complexRadialHartreeNonlinearity (rayField (ground hl))) (rayField q)=
      ⟪ground hl,q⟫_ℝ := by
  have jpos (r : ℝ) : 0≤J l r := by unfold J bubbleRadialEnergyDerivative; positivity
  have pos : ∀ᵐ r : ℝ ∂rayMeasure, 0<r := ae_restrict_mem measurableSet_Ioi
  have innerEq : (fun r => ⟪ground hl r,q r⟫_ℝ) =ᵐ[rayMeasure] (fun r => J l r*(q r).re) := by
    filter_upwards [jet hl] with r hr
    rw [hr,inner_real]
  have weighted : Integrable (fun r => J l r*|(q r).re|) rayMeasure := by
    apply ((L2.integrable_inner (𝕜:=ℝ) (ground hl) q).norm.integrableOn).congr
    filter_upwards [innerEq] with r hr
    simp only [hr,Real.norm_eq_abs,abs_mul,abs_of_nonneg (jpos r)]
  have mK : Measurable (k l) := by unfold k N bubble; fun_prop
  have hu := Complex.continuous_re.measurable.comp (Lp.stronglyMeasurable q).measurable
  have kp (r : ℝ) (hr : 0<r) : 0≤k l r := by unfold k N bubble; positivity
  have dual := RadialTailDuality.tail_pair mK hu kp (fun _ hs => tail hl hs) weighted
  have prim (r : ℝ) : (∫s in Ioc 0 r, (q s).re)=(energyPrimitive q r).re := by
    have hi : IntegrableOn (fun s => q s) (Ioc 0 r) :=
      (((Lp.memLp q).locallyIntegrable (by norm_num)).integrableOn_isCompact isCompact_uIcc).mono_set
        (Ioc_subset_Icc_self.trans Icc_subset_uIcc)
    exact integral_re (𝕜:=ℂ) (f:=fun s => q s) hi
  have ray (r : ℝ) (hr : 0<r) :
      r^2*⟪complexRadialHartreeNonlinearity (rayField (ground hl)) r,rayField q r⟫_ℝ =
      k l r*(∫s in Ioc 0 r, (q s).re) := by
    rw [physical_force hl hr,inner_real,prim,rayField,div_eq_mul_inv,← Complex.ofReal_inv]
    simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero,k]
    field_simp
  have trunc : (∫r in Ioi (0:ℝ), ⟪ground hl r,q r⟫_ℝ)=⟪ground hl,q⟫_ℝ := by
    rw [L2.inner_def]
    apply setIntegral_eq_integral_of_ae_compl_eq_zero
    filter_upwards [ground_positive hl] with r hg hn
    simp [hg (le_of_not_gt hn)]
  calc
    _ = ∫ r, k l r*(∫s in Ioc 0 r, (q s).re) ∂rayMeasure := integral_congr_ae (pos.mono ray)
    _ = ∫ r, J l r*(q r).re ∂rayMeasure := dual.2
    _ = _ := (integral_congr_ae innerEq).symm.trans trunc

#print axioms stationary_pair
end HBL.TypeIIDynamicSelection.GroundEnergyEuler
