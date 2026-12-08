import HBL.TypeIIDynamicSelection.PhysicalPhaseHessianTest
import HBL.TypeIIDynamicSelection.RadialEnergyProbe

noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace HBL.TypeIIDynamicSelection.PhaseHessianTest
open HBL.Modulation HBL.Modulation.Monopole HBL.Modulation.AffineTail

/-- Difference of the two original Hartree linearizations on the same
compact smooth probe. The identical Laplacians in the Hessian cancel. -/
def fieldGap (U : ℝ → ℂ) (r : ℝ) : ℂ :=
  actualHartreeComplexLinearization U probe r -
    actualHartreeComplexLinearization (fun x => (bubble x : ℂ)) probe r

/-- No bounded realization of the physical Hessian gap, on the given energy
probe, can satisfy an o(1/s) operator bound along the normalized inner phase
jet. The operator action is specified before any estimate on it. -/
theorem normalized_phase_excludes_fast_operator_norm
    (U : ℝ → ℝ → ℂ) (β : ℝ) (hβ : 0 < β)
    (hval : Tendsto (fun s => U s 1) atTop (𝓝 (bubble 1 : ℂ)))
    (hphase : Tendsto (fun s => s * (U s 1).im) atTop (𝓝 (β * firstPhaseAtOne)))
    (H : ℝ → (ComplexRadialDotH1 →L[ℝ] ComplexRadialDotH1)) (g : ComplexRadialDotH1)
    (hact : ∀ᶠ s : ℝ in atTop,
      unitRadialEnergyTrace (H s g).1 = (fieldGap (U s) 1).re ∧
      unitRadialEnergyTrace (H s g).2 = (fieldGap (U s) 1).im) :
    ¬ Tendsto (fun s => s * ‖H s‖) atTop (𝓝 0) := by
  intro hfast
  apply first_phase_excludes_integrable_hessian U β hβ hval hphase
  have upper := hfast.mul_const (2 * ‖g‖)
  rw [zero_mul] at upper
  apply squeeze_zero' _ _ upper
  · filter_upwards [eventually_ge_atTop (0:ℝ)] with s hs
    exact mul_nonneg hs (norm_nonneg _)
  · filter_upwards [eventually_ge_atTop (0:ℝ), hact] with s hs h
    have ht := unit_complex_radial_trace_operator_bound (H s) g
      (fieldGap (U s) 1) h.1 h.2
    change ‖response (U s) - response (fun x => (bubble x : ℂ))‖ ≤ _ at ht
    calc
      _ ≤ s * (2 * (‖H s‖ * ‖g‖)) := mul_le_mul_of_nonneg_left ht hs
      _ = _ := by ring

#print axioms normalized_phase_excludes_fast_operator_norm
end HBL.TypeIIDynamicSelection.PhaseHessianTest
