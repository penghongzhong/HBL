import HBL.TypeIIDynamicSelection.GalerkinTerminalCalibration

/-! A fixed smooth real radiation mode can be added to any interior
terminal test without altering its mass or current measurements there.
The cost in the energy norm is independent of the interior scale. -/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace HBL.TypeIIDynamicSelection.FixedExteriorTest
open TerminalMassRigidity QuadraticGalerkinTests QuadraticGalerkinEnergyDensity
open DynamicMassRadius RadiativeMassCalibration

def exterior (r : ℝ) : ℝ := tailCutoff r

theorem exterior_test : Test exterior := by
  refine ⟨tailCutoff.contDiff,tailCutoff.hasCompactSupport,?_⟩
  change tsupport (tailCutoff : ℝ → ℝ) ⊆ Ioi 0
  rw [tailCutoff.tsupport_eq]
  intro r hr
  rw [Metric.mem_closedBall,Real.dist_eq,abs_le] at hr
  change -(2:ℝ)≤r-11/2 ∧ r-11/2≤2 at hr
  exact show 0<r by linarith [hr.1]

theorem exterior_zero {r : ℝ} (hr : r≤2) : exterior r=0 := by
  apply tailCutoff.zero_of_le_dist
  rw [Real.dist_eq,abs_of_nonpos (show r-11/2≤0 by linarith)]
  change (2:ℝ) ≤ -(r-11/2)
  linarith

theorem exterior_plateau {r : ℝ} (hr : r∈Icc (5:ℝ) 6) : exterior r=1 := by
  apply tailCutoff.one_of_mem_closedBall
  rw [Metric.mem_closedBall,Real.dist_eq,abs_le]
  change -(1:ℝ)≤r-11/2 ∧ r-11/2≤1
  constructor <;> linarith [hr.1,hr.2]

theorem add_test {f g : ℝ → ℝ} (hf : Test f) (hg : Test g) : Test (f+g) := by
  exact ⟨hf.1.add hg.1,hf.2.1.add hg.2.1,(tsupport_add f g).trans (union_subset hf.2.2 hg.2.2)⟩

theorem smoothRay_add {f g : ℝ → ℝ} (hf : Test f) (hg : Test g) :
    smoothRay (f+g) (add_test hf hg)=smoothRay f hf+smoothRay g hg := by
  apply Lp.ext
  filter_upwards [smoothRay_ae (f+g) (add_test hf hg),smoothRay_ae f hf,smoothRay_ae g hg,
    Lp.coeFn_add (smoothRay f hf) (smoothRay g hg)] with r hs h₁ h₂ hp
  rw [hs,hp,Pi.add_apply,h₁,h₂]
  rw [show deriv (f+g) r=deriv f r+deriv g r from
    (((hf.1.differentiable (by simp) r).hasDerivAt).add ((hg.1.differentiable (by simp) r).hasDerivAt)).deriv]
  exact Complex.ofReal_add _ _

/-- The same additional norm works for every scale and every interior pair. -/
theorem exterior_energy {f : ℝ → ℝ} (hf : Test f) :
    ‖smoothRay (f+exterior) (add_test hf exterior_test)‖ ≤
      ‖smoothRay f hf‖+‖smoothRay exterior exterior_test‖ := by
  rw [smoothRay_add]
  exact norm_add_le _ _

theorem pair_interior (f g : ℝ → ℝ) {r : ℝ} (hr : r≤2) :
    modelPair (f+exterior) g r=modelPair f g r := by
  simp only [modelPair,Pi.add_apply,exterior_zero hr,add_zero]

/-- All local mass and current measurements persist at the exact same
radius. The joint normalized exterior mass is one if the input core
vanishes throughout the exterior observation interval. -/
theorem add_exterior_measurements (f g : ℝ → ℝ) {l K : ℝ} (hl : 0<l) (hl2 : l<2)
    (shell : ∀ r∈Icc (5:ℝ) 6, f r=0 ∧ g r=0) :
    let P := modelPair f g
    let Q := modelPair (f+exterior) g
    massInside (fun _ => Q) 0 l=massInside (fun _ => P) 0 l ∧
    transverse K (fun _ => Q) 0 l=transverse K (fun _ => P) 0 l ∧
    current (fun _ => Q) 0 l=current (fun _ => P) 0 l ∧
    (∫ r in (5:ℝ)..6, ‖Q r‖^2)=1 := by
  let P := modelPair f g
  let Q := modelPair (f+exterior) g
  have atPoint : Q l=P l := pair_interior f g hl2.le
  have eqNear : Q =ᶠ[𝓝 l] P := by
    filter_upwards [Iio_mem_nhds hl2] with r hr using pair_interior f g (le_of_lt hr)
  refine ⟨?_,?_,?_,?_⟩
  · apply intervalIntegral.integral_congr
    intro r hr
    rw [uIcc_of_le hl.le] at hr
    exact congrArg (fun v : ℂ => ‖v‖^2) (pair_interior f g (hr.2.trans hl2.le))
  · change 2*K*l-‖Q l‖^2=2*K*l-‖P l‖^2
    rw [atPoint]
  · change (star (Q l)*deriv Q l).im=(star (P l)*deriv P l).im
    rw [atPoint,eqNear.deriv_eq]
  · change (∫ r in (5:ℝ)..6, ‖Q r‖^2)=1
    calc
      _ = ∫ _r in (5:ℝ)..6, (1:ℝ) := by
        apply intervalIntegral.integral_congr
        intro r hr
        rw [uIcc_of_le (by norm_num : (5:ℝ)≤6)] at hr
        simp [Q,modelPair,(shell r hr).1,(shell r hr).2,exterior_plateau hr]
      _ = _ := by norm_num [intervalIntegral.integral_const]

#print axioms exterior_test
#print axioms smoothRay_add
#print axioms exterior_energy
#print axioms add_exterior_measurements
end HBL.TypeIIDynamicSelection.FixedExteriorTest
