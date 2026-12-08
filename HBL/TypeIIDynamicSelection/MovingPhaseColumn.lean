import HBL.TypeIIDynamicSelection.GaugePhysical

/-! The phase direction of the full nonautonomous linearized equation,
with an arbitrary real time-dependent modulation coefficient. -/

noncomputable section
open Set Filter
open scoped Topology
namespace HBL.TypeIIDynamicSelection.MovingPhaseColumn
open HBL.Modulation.Monopole

def linearizedResidual (U V : ℝ → ℝ → ℂ) (b omega s r : ℝ) : ℂ :=
  Complex.I * deriv (fun t => V t r) s + complexRadialLaplacian (V s) r +
    actualHartreeComplexLinearization (U s) (V s) r +
    Complex.I * (b : ℂ) * complexRadialDilation (V s) r + (omega : ℂ) * V s r

private theorem phase_pair (z : ℂ) (a : ℝ) :
    actualHartreeComplexRealPair z ((a : ℂ)*Complex.I*z) = 0 := by
  simp [actualHartreeComplexRealPair,Complex.mul_re,Complex.mul_im]
  ring

theorem nonlinear_phase_column (U : ℝ → ℂ) (a r : ℝ) :
    actualHartreeComplexLinearization U (fun x => (a : ℂ)*Complex.I*U x) r =
      (a : ℂ)*Complex.I*complexRadialHartreeNonlinearity U r := by
  have hp : radialHartreePotential (fun _ : ℝ => (0 : ℝ)) r = 0 := by
    simp [radialHartreePotential]
  simp only [actualHartreeComplexLinearization,actualHartreeComplexCubicLinear,
    actualHartreeComplexDensityLinear,phase_pair,mul_zero,zero_mul,
    Complex.ofReal_zero,add_zero,hp,complexRadialHartreeNonlinearity]
  ring

theorem modulated_phase_column (U : ℝ → ℝ → ℂ) (a : ℝ → ℝ) (b omega s r da : ℝ)
    (hr : 0 < r) (ha : HasDerivAt a da s)
    (ht : DifferentiableAt ℝ (fun t => U t r) s)
    (hx : ∀ x, 0 < x → DifferentiableAt ℝ (U s) x)
    (hxx : DifferentiableAt ℝ (deriv (U s)) r) :
    linearizedResidual U (fun t x => (a t : ℂ)*Complex.I*U t x) b omega s r =
      (a s : ℂ)*Complex.I*complexRadialRenormalizedResidual U b omega s r -
        (da : ℂ)*U s r := by
  let m : ℂ := (a s : ℂ)*Complex.I
  have hf : deriv (fun x => m*U s x) =ᶠ[𝓝 r] fun x => m*deriv (U s) x := by
    filter_upwards [Ioi_mem_nhds hr] with x hxpos using ((hx x hxpos).hasDerivAt.const_mul m).deriv
  have h2 := (hxx.hasDerivAt.const_mul m).congr_of_eventuallyEq hf
  have htime : deriv (fun t => (a t : ℂ)*Complex.I*U t r) s =
      (da : ℂ)*Complex.I*U s r + (a s : ℂ)*Complex.I*deriv (fun t => U t r) s :=
    ((ha.ofReal_comp.mul_const Complex.I).mul ht.hasDerivAt).deriv
  have hs1 : deriv (fun x => (a s : ℂ)*Complex.I*U s x) r = m*deriv (U s) r := hf.eq_of_nhds
  have hs2 : deriv (deriv (fun x => (a s : ℂ)*Complex.I*U s x)) r =
      m*deriv (deriv (U s)) r := h2.deriv
  unfold linearizedResidual complexRadialRenormalizedResidual complexRadialLaplacian complexRadialDilation
  rw [nonlinear_phase_column, htime, hs2, hs1]
  dsimp [m]
  linear_combination ((da : ℂ)*U s r)*Complex.I_sq

#print axioms nonlinear_phase_column
#print axioms modulated_phase_column
end HBL.TypeIIDynamicSelection.MovingPhaseColumn
