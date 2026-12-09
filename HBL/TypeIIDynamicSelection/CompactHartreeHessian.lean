import HBL.TypeIIDynamicSelection.QuadraticStaticHessian
import HBL.TypeIIDynamicSelection.QuadraticWeakLimit
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-! Compact lower-order error for the full radial ground-state Hessian, with an
explicit tail bound uniform over every energy coordinate and Galerkin dimension. -/
noncomputable section
open MeasureTheory Set Filter
open scoped Topology InnerProductSpace
namespace HBL.TypeIIDynamicSelection.CompactHartreeHessian
open HBL.Modulation HBL.Modulation.Monopole
open TerminalMassRigidity QuadraticTypeII QuadraticWeakLimit
open QuadraticStaticHessian RadialHartreePotentialEnergy

def localMass (q : RayL2) (R : ℝ) := ∫ r in Ioc 0 R, ‖energyPrimitive q r‖^2

/-- The local physical mass is sequentially continuous for weak energy convergence. -/
theorem localMass_of_weak {q : ℕ → RayL2} {z : RayL2}
    (hw : ∀ w : RayL2, Tendsto (fun n => ⟪w,q n⟫_ℂ) atTop (𝓝 ⟪w,z⟫_ℂ)) (R : ℝ) :
    Tendsto (fun n => localMass (q n) R) atTop (𝓝 (localMass z R)) := by
  obtain ⟨M,hM⟩ := energy_bounded_of_weak hw
  let B := fun r : ℝ => (Real.sqrt r*M)^2
  have hB : Continuous B := (Real.continuous_sqrt.mul continuous_const).pow 2
  apply tendsto_integral_of_dominated_convergence B
  · intro n
    exact ((continuous_primitive (q n)).norm.pow 2).aestronglyMeasurable
  · exact hB.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  · intro n
    filter_upwards with r
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) ((primitive_estimate _ _).trans
      (mul_le_mul_of_nonneg_left (hM n) (Real.sqrt_nonneg r))) 2
  · exact Eventually.of_forall fun r => (primitive_at_of_weak hw r).norm.pow 2

private def density (q : RayL2) (r : ℝ) := ‖energyPrimitive q r‖^2/(1+r^2)^2

private theorem weight_tail {R : ℝ} (hR : 0 ≤ R) :
    IntegrableOn (fun r : ℝ => r/(1+r^2)^2) (Ioi R) ∧
    (∫ r in Ioi R, r/(1+r^2)^2) = 1/(2*(1+R^2)) := by
  let F : ℝ → ℝ := fun r => (-1/2)/(1+r^2)
  have hd (r : ℝ) : HasDerivAt F (r/(1+r^2)^2) r := by
    apply ((hasDerivAt_const r (-1/2 : ℝ)).div (((hasDerivAt_id r).pow 2).const_add 1)
      (by dsimp; positivity)).congr_deriv
    dsimp
    ring
  have ht : Tendsto (fun r : ℝ => 1+r^2) atTop atTop :=
    tendsto_const_nhds.add_atTop (tendsto_pow_atTop (by norm_num : 2≠0))
  have hF : Tendsto F atTop (𝓝 0) := by
    simpa [F,div_eq_mul_inv] using ht.inv_tendsto_atTop.const_mul (-1/2:ℝ)
  have hp (r : ℝ) (hr : r ∈ Ioi R) : 0 ≤ r/(1+r^2)^2 :=
    div_nonneg (hR.trans (le_of_lt hr)) (sq_nonneg _)
  refine ⟨integrableOn_Ioi_deriv_of_nonneg' (fun r _ => hd r) hp hF,?_⟩
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' (fun r _ => hd r) hp hF]
  dsimp [F]
  field_simp [show 1+R^2≠0 by positivity]
  ring

private theorem density_bound (q : RayL2) {R : ℝ} (hR : 0 ≤ R) :
    Integrable (density q) rayMeasure ∧
    (∫ r, density q r ∂rayMeasure) ≤ localMass q R+‖q‖^2/(2*(1+R^2)) := by
  have cp := (continuous_primitive q).norm.pow 2
  have cd : Continuous (density q) := cp.div (by fun_prop) (by intro r; positivity)
  have idin : IntegrableOn (density q) (Ioc 0 R) := cd.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have inn := setIntegral_mono_on idin (cp.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
    measurableSet_Ioc (fun r _ => show density q r ≤ _ from
      div_le_self (sq_nonneg _) (by nlinarith [sq_nonneg r, sq_nonneg (r^2)]))
  obtain ⟨iw,vw⟩ := weight_tail hR
  let W := fun r : ℝ => ‖q‖^2*(r/(1+r^2)^2)
  have iW : IntegrableOn W (Ioi R) := iw.const_mul _
  have bd (r : ℝ) (hr : r ∈ Ioi R) : density q r ≤ W r := by
    have h := pow_le_pow_left₀ (norm_nonneg _) (primitive_estimate q r) 2
    rw [mul_pow,Real.sq_sqrt (hR.trans (le_of_lt hr))] at h
    dsimp [density,W]
    rw [← mul_div_assoc,mul_comm (‖q‖^2)]
    exact div_le_div_of_nonneg_right h (sq_nonneg _)
  have idout : IntegrableOn (density q) (Ioi R) := iW.mono' cd.measurable.aestronglyMeasurable (by
    filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioi (a:=R))] with r hr
    simpa only [Real.norm_of_nonneg (show 0 ≤ density q r by unfold density; positivity)] using bd r hr)
  have out := setIntegral_mono_on idout iW measurableSet_Ioi bd
  change (∫ r in Ioi R, density q r) ≤ ∫ r in Ioi R, ‖q‖^2*(r/(1+r^2)^2) at out
  rw [integral_const_mul,vw] at out
  have hd : Disjoint (Ioc (0:ℝ) R) (Ioi R) := disjoint_left.mpr fun _ hx hy => (not_lt_of_ge hx.2) hy
  unfold rayMeasure
  rw [← Ioc_union_Ioi_eq_Ioi hR,setIntegral_union hd measurableSet_Ioi idin idout]
  change (∫ r in Ioc 0 R, density q r) ≤ localMass q R at inn
  rw [← mul_div_assoc,mul_one] at out
  exact ⟨idin.union idout,add_le_add inn out⟩

private theorem density_eq (q : RayL2) {r : ℝ} (hr : 0<r) :
    massDensity (fun x => (rayField q x).re) r+
    massDensity (fun x => (rayField q x).im) r = density q r := by
  have hprod : r^2*‖rayField q r‖^2=‖energyPrimitive q r‖^2 := by
    rw [rayField,norm_div,Complex.norm_real,Real.norm_of_nonneg hr.le,div_pow]
    field_simp
  unfold massDensity density
  rw [show bubble r^4=(bubble r^2)^2 by ring,bubble_sq]
  rw [← hprod,Complex.sq_norm,Complex.normSq_apply]
  field_simp [show 1+r^2≠0 by positivity]

theorem component_integrable (q : RayL2) :
    let f := fun r => (rayField q r).re
    let g := fun r => (rayField q r).im
    Integrable (massDensity f) rayMeasure ∧ Integrable (massDensity g) rayMeasure := by
  intro f g
  obtain ⟨idens,_⟩ := density_bound q (R:=0) le_rfl
  have hu := (continuous_primitive q).measurable.div Complex.continuous_ofReal.measurable
  have mf : Measurable f := Complex.continuous_re.measurable.comp hu
  have mg : Measurable g := Complex.continuous_im.measurable.comp hu
  have pos : ∀ᵐ r : ℝ ∂rayMeasure, 0<r := ae_restrict_mem measurableSet_Ioi
  have heq : (fun r => massDensity f r+massDensity g r) =ᵐ[rayMeasure] density q :=
    pos.mono fun _ hr => density_eq q hr
  have imass (v w : ℝ → ℝ) (mv : Measurable v)
      (h : (fun r => massDensity v r+massDensity w r) =ᵐ[rayMeasure] density q) :
      Integrable (massDensity v) rayMeasure := by
    have mw : Measurable bubble := by unfold bubble; fun_prop
    have mm : Measurable (massDensity v) :=
      ((measurable_id.pow_const 2).mul (mw.pow_const 4)).mul (mv.pow_const 2)
    apply idens.mono' mm.aestronglyMeasurable
    filter_upwards [h] with r hr
    rw [← hr,Real.norm_of_nonneg (show 0≤massDensity v r by unfold massDensity; positivity)]
    exact le_add_of_nonneg_right (by unfold massDensity; positivity)
  have hif := imass f g mf heq
  have hig := imass g f mg (by simpa only [add_comm] using heq)
  exact ⟨hif,hig⟩

/-- The full quadratic form is bounded below by the kinetic term minus
a local physical mass and an explicitly vanishing energy error. -/
theorem garding (q : RayL2) {R : ℝ} (hR : 0 ≤ R) :
    let f := fun r => (rayField q r).re
    let g := fun r => (rayField q r).im
    kinetic f+kinetic g-21*localMass q R-21*‖q‖^2/(2*(1+R^2)) ≤ realForm f+imagForm g := by
  intro f g
  obtain ⟨_,bd⟩ := density_bound q hR
  have hu := (continuous_primitive q).measurable.div Complex.continuous_ofReal.measurable
  have mf : Measurable f := Complex.continuous_re.measurable.comp hu
  have pos : ∀ᵐ r : ℝ ∂rayMeasure, 0<r := ae_restrict_mem measurableSet_Ioi
  have heq : (fun r => massDensity f r+massDensity g r) =ᵐ[rayMeasure] density q :=
    pos.mono fun _ hr => density_eq q hr
  obtain ⟨hif,hig⟩ := component_integrable q
  have he : mass f+mass g = ∫ r, density q r ∂rayMeasure :=
    (integral_add hif hig).symm.trans (integral_congr_ae heq)
  have h := hessian_lower_bounds f g mf hif
  have hp : 0 ≤ mass g := integral_nonneg fun r => by unfold massDensity; positivity
  rw [← he] at bd
  rw [mul_div_assoc]
  linarith only [h.1,h.2,bd,hp]

/-- A single cutoff works simultaneously for the whole energy space at any
prescribed relative error. -/
theorem relative_garding {η : ℝ} (hη : 0<η) :
    ∃ R : ℝ, 0<R ∧ ∀ q : RayL2,
      let f := fun r => (rayField q r).re
      let g := fun r => (rayField q r).im
      kinetic f+kinetic g-21*localMass q R-η*‖q‖^2 ≤ realForm f+imagForm g := by
  let R := 21/η+1
  have hR : 1≤R := by dsimp [R]; linarith [div_nonneg (by norm_num : (0:ℝ)≤21) hη.le]
  have hR0 : 0<R := lt_of_lt_of_le zero_lt_one hR
  have hr : η*R=21+η := by dsimp [R]; field_simp [hη.ne']
  have hc : 21/(2*(1+R^2))≤η := by
    apply (div_le_iff₀ (by positivity)).2
    nlinarith only [hr,hη.le,mul_nonneg hη.le (mul_nonneg hR0.le (sub_nonneg.mpr hR))]
  refine ⟨R,hR0,fun q => ?_⟩
  have h := garding q hR0.le
  dsimp only at h ⊢
  have ht := mul_le_mul_of_nonneg_right hc (sq_nonneg ‖q‖)
  rw [show (21:ℝ)/(2*(1+R^2))*‖q‖^2=21*‖q‖^2/(2*(1+R^2)) by ring] at ht
  exact (sub_le_sub_left ht _).trans h

#print axioms localMass_of_weak
#print axioms relative_garding
#print axioms component_integrable
#print axioms garding
end HBL.TypeIIDynamicSelection.CompactHartreeHessian
