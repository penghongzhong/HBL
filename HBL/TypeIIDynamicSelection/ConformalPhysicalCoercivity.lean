import HBL.TypeIIDynamicSelection.QuadraticStaticHessian
import HBL.TypeIIDynamicSelection.ConformalRadialLift
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! The exact pullback of the physical radial mass and kinetic energy.
An antiderivative for the positive kinetic density automatically proves
integrability at both ends of the open ray. -/
noncomputable section
open MeasureTheory Set Filter
open scoped Topology
namespace HBL.TypeIIDynamicSelection.ConformalPhysicalCoercivity
open HBL.Modulation HBL.Modulation.Monopole
open HBL.TypeIIDynamicSelection
open QuadraticStaticHessian
private abbrev W := HBL.Modulation.bubble
private abbrev μ := RadialHartreePotentialEnergy.rayMeasure

private def prim (f : ℝ → ℝ) (x : ℝ) := ∫y in (0:ℝ)..x, f y^2

private theorem pjet {f : ℝ → ℝ} (hc : Continuous f) (x : ℝ) :
    HasDerivAt (prim f) (f x^2) x := intervalIntegral.integral_hasDerivAt_right
  ((hc.pow 2).intervalIntegrable _ _) (hc.pow 2).aestronglyMeasurable.stronglyMeasurableAtFilter
  (hc.pow 2).continuousAt

private theorem pull_prim {f : ℝ → ℝ} (hc : Continuous f) (r : ℝ) :
    HasDerivAt (fun y => prim f (Real.arctan y)) (f (Real.arctan r)^2 / (1+r^2)) r := by
  simpa only [div_eq_mul_inv,Function.comp_def] using (pjet hc _).comp r (Real.hasDerivAt_arctan' r)

private theorem lim_prim {f : ℝ → ℝ} (hc : Continuous f) :
    Tendsto (fun r => prim f (Real.arctan r)) atTop (𝓝 (ConformalRadialGap.mass f)) :=
  (pjet hc ConformalRadialGap.edge).continuousAt.tendsto.comp
    (Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds)

private theorem wjet (r : ℝ) : HasDerivAt W (-r*W r/(1+r^2)) r := by
  let S := Real.sqrt (1+r^2)
  have hS : 0 < S := by dsimp [S]; positivity
  have h : HasDerivAt (fun x : ℝ => Real.sqrt (1+x^2)) ((1/(2*S))*(2*r)) r := by
    convert (Real.hasDerivAt_sqrt (by positivity : 1+r^2 ≠ 0)).comp r
      (((hasDerivAt_id r).pow 2).const_add 1) using 1 <;> simp [Function.comp_def,S]
  apply (h.inv hS.ne').congr_deriv
  change -((1/(2*S))*(2*r))/S^2 = -r*S⁻¹/(1+r^2)
  rw [← show S^2=1+r^2 from Real.sq_sqrt (by positivity)]
  field_simp

private theorem lift_slope {g h : ℝ → ℝ} (gc : ContDiff ℝ 1 g) (hc : ContDiff ℝ 1 h)
    (eq : ∀ r > 0, h (Real.arctan r) = r*W r*g r) {r : ℝ} (hr : 0 < r) :
    deriv h (Real.arctan r) = W r*(g r+r*(1+r^2)*deriv g r) := by
  have e : (fun t => h (Real.arctan t)) =ᶠ[𝓝 r] (fun t => t*W t*g t) :=
    by filter_upwards [Ioi_mem_nhds hr] with t ht; exact eq t ht
  have l := ((hc.differentiable one_ne_zero _).hasDerivAt).comp r (Real.hasDerivAt_arctan r)
  have k := (((hasDerivAt_id r).mul (wjet r)).mul ((gc.differentiable one_ne_zero r).hasDerivAt)).congr_of_eventuallyEq e
  have hh := l.unique k
  dsimp only [id_eq] at hh
  field_simp at hh
  rw [hh]
  dsimp
  ring

private def flux (g : ℝ → ℝ) (r : ℝ) := r*g r^2/(1+r^2)
private theorem flux_jet {g : ℝ → ℝ} (gc : ContDiff ℝ 1 g) (r : ℝ) :
    HasDerivAt (flux g) ((1-r^2)*g r^2/(1+r^2)^2+2*r*g r*deriv g r/(1+r^2)) r := by
  apply (((hasDerivAt_id r).mul ((gc.differentiable one_ne_zero r).hasDerivAt.pow 2)).div
    (((hasDerivAt_id r).pow 2).const_add 1) (by dsimp; positivity)).congr_deriv
  dsimp
  field_simp
  ring

/-- Both weighted physical integrals are finite, with their exact values
in the conformal coordinate. Only the positive-ray identity for the lift is used. -/
theorem physical_integrals {g h : ℝ → ℝ} (gc : ContDiff ℝ 1 g)
    (hc : ContDiff ℝ 1 h) (eq : ∀ r > 0, h (Real.arctan r)=r*W r*g r) :
    Integrable (massDensity g) μ ∧ Integrable (fun r => r^2*(deriv g r)^2) μ ∧
      mass g = ConformalRadialGap.mass h ∧
      kinetic g = ConformalRadialGap.mass (deriv h) - ConformalRadialGap.mass h := by
  have dc := hc.continuous_deriv le_rfl
  let F := fun r => prim h (Real.arctan r)
  let E := fun r => (prim (deriv h) (Real.arctan r)-F r) - flux g r
  have fjet (r : ℝ) (hr : r ∈ Ioi 0) : HasDerivAt F (massDensity g r) r := by
    apply (pull_prim hc.continuous r).congr_deriv
    rw [eq _ hr]
    unfold massDensity
    rw [mul_pow,mul_pow,show W r^4=(W r^2)^2 by ring,bubble_sq]
    field_simp
  have kjet (r : ℝ) (hr : r ∈ Ioi 0) : HasDerivAt E (r^2*(deriv g r)^2) r := by
    apply (((pull_prim dc r).sub (pull_prim hc.continuous r)).sub (flux_jet gc r)).congr_deriv
    rw [lift_slope gc hc eq hr,eq _ hr,mul_pow,mul_pow,mul_pow,bubble_sq]
    field_simp
    ring
  have fcont : ContinuousAt F 0 := (pull_prim hc.continuous 0).continuousAt
  have kcont : ContinuousAt E 0 := ((pull_prim dc 0).continuousAt.sub fcont).sub (flux_jet gc 0).continuousAt
  have fpos (r : ℝ) (_ : r ∈ Ioi 0) : 0 ≤ massDensity g r := by unfold massDensity; positivity
  have kpos (r : ℝ) (_ : r ∈ Ioi 0) : 0 ≤ r^2*(deriv g r)^2 := by positivity
  have fLim : Tendsto F atTop (𝓝 (ConformalRadialGap.mass h)) := lim_prim hc.continuous
  have flux0 : Tendsto (flux g) atTop (𝓝 0) := by
    have lh : Tendsto (fun r => h (Real.arctan r)) atTop (𝓝 (h ConformalRadialGap.edge)) :=
      hc.continuous.continuousAt.tendsto.comp (Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds)
    apply Filter.Tendsto.congr' _ (show Tendsto (fun r => h (Real.arctan r)^2/r) atTop (𝓝 0) from
      (lh.pow 2).div_atTop tendsto_id)
    filter_upwards [Ioi_mem_atTop (0:ℝ)] with r hr
    change 0 < r at hr
    rw [eq r hr,mul_pow,mul_pow,bubble_sq,flux]
    field_simp
  have eLim : Tendsto E atTop (𝓝 (ConformalRadialGap.mass (deriv h)-ConformalRadialGap.mass h)) := by
    simpa only [sub_zero] using ((lim_prim dc).sub fLim).sub flux0
  refine ⟨integrableOn_Ioi_deriv_of_nonneg fcont.continuousWithinAt fjet fpos fLim,
    integrableOn_Ioi_deriv_of_nonneg kcont.continuousWithinAt kjet kpos eLim,?_,?_⟩
  · simpa [mass,F,prim] using integral_Ioi_of_hasDerivAt_of_nonneg fcont.continuousWithinAt fjet fpos fLim
  · simpa [kinetic,E,F,prim,flux] using integral_Ioi_of_hasDerivAt_of_nonneg kcont.continuousWithinAt kjet kpos eLim

/-- Quantitative coercivity of the genuine physical real and imaginary forms
after eliminating respectively the first two and first conformal sine modes. -/
theorem physical_radial_gap {f g F G : ℝ → ℝ}
    (fc : ContDiff ℝ 1 f) (gc : ContDiff ℝ 1 g)
    (Fc : ContDiff ℝ 1 F) (Gc : ContDiff ℝ 1 G)
    (Feq : ∀ r > 0, F (Real.arctan r)=r*W r*f r)
    (Geq : ∀ r > 0, G (Real.arctan r)=r*W r*g r)
    (F0 : F 0=0) (Fe : F ConformalRadialGap.edge=0)
    (G0 : G 0=0) (Ge : G ConformalRadialGap.edge=0)
    (F2 : ConformalRadialGap.paired F (ConformalRadialGap.wave 2)=0)
    (F4 : ConformalRadialGap.paired F (ConformalRadialGap.wave 4)=0)
    (G2 : ConformalRadialGap.paired G (ConformalRadialGap.wave 2)=0) :
    kinetic f/8 ≤ realForm f ∧ 5*kinetic g/8 ≤ imagForm g := by
  obtain ⟨im,_,fm,fk⟩ := physical_integrals fc Fc Feq
  obtain ⟨_,_,gm,gk⟩ := physical_integrals gc Gc Geq
  have r := ConformalRadialGap.real_mode_gap (fun x => (Fc.differentiable one_ne_zero x).hasDerivAt)
    (Fc.continuous_deriv le_rfl) F0 Fe F2 F4
  have i := ConformalRadialGap.imaginary_mode_gap (fun x => (Gc.differentiable one_ne_zero x).hasDerivAt)
    (Gc.continuous_deriv le_rfl) G0 Ge G2
  have H := hessian_lower_bounds f g fc.continuous.measurable im
  constructor <;> linarith [H.1,H.2]

/-- Coercivity on the constrained physical test functions.  The Hessian
is the same differentiated nonlocal form as in the moving-energy identity. -/
theorem physical_ground_state_coercivity {f g : ℝ → ℝ}
    (fc : ContDiff ℝ 1 f) (gc : ContDiff ℝ 1 g)
    (fs : HasCompactSupport f) (gs : HasCompactSupport g)
    (f2 : ConformalRadialGap.paired (ConformalRadialLift.lift f) (ConformalRadialGap.wave 2)=0)
    (f4 : ConformalRadialGap.paired (ConformalRadialLift.lift f) (ConformalRadialGap.wave 4)=0)
    (g2 : ConformalRadialGap.paired (ConformalRadialLift.lift g) (ConformalRadialGap.wave 2)=0) :
    let H := MovingHartreeWork.halfBackground (fun r => (W r : ℂ))
      (fun r => (⟨f r,g r⟩ : ℂ)) (fun r => (⟨f r,g r⟩ : ℂ))
    Integrable H (μ.prod μ) ∧
      kinetic f/8 + 5*kinetic g/8 ≤ kinetic f + kinetic g - ∫z, H z ∂μ.prod μ := by
  have fr := ConformalRadialLift.lift_regular fc fs
  have gr := ConformalRadialLift.lift_regular gc gs
  have fl (r : ℝ) (_ : 0 < r) := ConformalRadialLift.lift_arctan f r
  have gl (r : ℝ) (_ : 0 < r) := ConformalRadialLift.lift_arctan g r
  have pos := physical_radial_gap fc gc fr gr fl gl
    (ConformalRadialLift.lift_zero _) (ConformalRadialLift.lift_edge _)
    (ConformalRadialLift.lift_zero _) (ConformalRadialLift.lift_edge _) f2 f4 g2
  have actual := physical_hessian_identity f g fc.continuous.measurable gc.continuous.measurable
    (physical_integrals fc fr fl).1 (physical_integrals gc gr gl).1
  exact ⟨actual.1,(add_le_add pos.1 pos.2).trans_eq actual.2.symm⟩

#print axioms physical_ground_state_coercivity

#print axioms physical_radial_gap

#print axioms physical_integrals
end HBL.TypeIIDynamicSelection.ConformalPhysicalCoercivity
