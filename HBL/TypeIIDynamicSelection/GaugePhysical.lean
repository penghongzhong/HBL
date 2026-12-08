import HBL.TypeIIDynamicSelection.ActualHartreeComplexTaylorBubbleBound
import HBL.MonopoleComplexResidual
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic

/-! Exact variable spatial phase in the true nonlocal linearization and in
the full renormalized Hartree equation. No bound on the phase is required. -/
noncomputable section
open Set Filter
open scoped Topology
namespace HBL.TypeIIDynamicSelection.GaugePhysical
open HBL.Modulation HBL.Modulation.Monopole

/-- Multiplication by the genuine pointwise unit phase. -/
def unitPhase (a : ℝ) : ℂ := Complex.exp ((a : ℂ) * Complex.I)

private theorem norm_phase (a : ℝ) : ‖unitPhase a‖ = 1 := by
  simp [unitPhase,Complex.norm_exp]

private theorem pair_unit {m : ℂ} (hm : ‖m‖ = 1) (u h : ℂ) :
    actualHartreeComplexRealPair (m*u) (m*h) = actualHartreeComplexRealPair u h := by
  have hd := Complex.sq_norm m
  rw [hm,one_pow,Complex.normSq_apply] at hd
  simp only [actualHartreeComplexRealPair,Complex.mul_re,Complex.mul_im]
  linear_combination (u.re*h.re + u.im*h.im) * (-hd)

/-- Conjugacy of the full real-linear Hartree Hessian by every
space-dependent unitary multiplier, including its nonlocal density row. -/
theorem spatial_unit_hessian (m U h : ℝ → ℂ) (hm : ∀ x, ‖m x‖ = 1) (r : ℝ) :
    actualHartreeComplexLinearization (fun x => m x*U x) (fun x => m x*h x) r =
      m r*actualHartreeComplexLinearization U h r := by
  have hn (x : ℝ) : ‖m x * U x‖ = ‖U x‖ := by rw [norm_mul,hm,one_mul]
  simp only [actualHartreeComplexLinearization,actualHartreeComplexCubicLinear,
    actualHartreeComplexCubic,actualHartreeComplexDensityLinear,hn,pair_unit (hm _)]
  ring

theorem spatial_unit_nonlinearity (m U : ℝ → ℂ) (hm : ∀ x, ‖m x‖ = 1) (r : ℝ) :
    complexRadialHartreeNonlinearity (fun x => m x*U x) r =
      m r*complexRadialHartreeNonlinearity U r := by
  have hn (x : ℝ) : ‖m x * U x‖ = ‖U x‖ := by rw [norm_mul,hm,one_mul]
  simp only [complexRadialHartreeNonlinearity,hn]
  ring

private theorem phase_deriv {p : ℝ → ℝ} {x a : ℝ} (h : HasDerivAt p a x) :
    HasDerivAt (fun y => unitPhase (p y)) (unitPhase (p x) * Complex.I * (a:ℂ)) x := by
  have H := (Complex.hasDerivAt_exp _).comp x (h.ofReal_comp.mul_const Complex.I)
  exact H.congr_deriv (by dsimp [unitPhase]; ring)

private theorem phase_field_deriv {p : ℝ → ℝ} {Z : ℝ → ℂ} {x : ℝ}
    (hp : DifferentiableAt ℝ p x) (hZ : DifferentiableAt ℝ Z x) :
    HasDerivAt (fun y => unitPhase (p y)*Z y)
      (unitPhase (p x)*(deriv Z x + Complex.I*((deriv p x : ℝ):ℂ)*Z x)) x := by
  exact ((phase_deriv hp.hasDerivAt).mul hZ.hasDerivAt).congr_deriv (by ring)

/-- Radial derivative of the conjugated field, including both derivatives
on the spatial gauge. Only a positive-ray neighbourhood is used. -/
theorem spatial_phase_laplacian (p : ℝ → ℝ) (Z : ℝ → ℂ) {r : ℝ} (hr : 0<r)
    (hp : ∀ x, 0<x → DifferentiableAt ℝ p x)
    (hZ : ∀ x, 0<x → DifferentiableAt ℝ Z x)
    (hpp : DifferentiableAt ℝ (deriv p) r) (hZZ : DifferentiableAt ℝ (deriv Z) r) :
    complexRadialLaplacian (fun y => unitPhase (p y)*Z y) r =
      unitPhase (p r) * (complexRadialLaplacian Z r +
        2*Complex.I*((deriv p r : ℝ):ℂ)*deriv Z r +
        (Complex.I*(((deriv (deriv p) r : ℝ):ℂ) + (2/(r:ℂ))*((deriv p r : ℝ):ℂ)) -
          ((deriv p r : ℝ):ℂ)^2)*Z r) := by
  have eq : deriv (fun y => unitPhase (p y) * Z y) =ᶠ[𝓝 r]
      fun x => unitPhase (p x)*(deriv Z x+Complex.I*((deriv p x : ℝ):ℂ)*Z x) := by
    filter_upwards [Ioi_mem_nhds hr] with x hx using (phase_field_deriv (hp x hx) (hZ x hx)).deriv
  have hd := (phase_deriv (hp r hr).hasDerivAt).mul (hZZ.hasDerivAt.add
    ((hpp.hasDerivAt.ofReal_comp.const_mul Complex.I).mul (hZ r hr).hasDerivAt))
  have hex : HasDerivAt (fun x => unitPhase (p x) * (deriv Z x + Complex.I*((deriv p x : ℝ):ℂ)*Z x))
      (unitPhase (p r)*Complex.I*((deriv p r : ℝ):ℂ)*(deriv Z r + Complex.I*((deriv p r : ℝ):ℂ)*Z r) +
       unitPhase (p r)*(deriv (deriv Z) r + (Complex.I*((deriv (deriv p) r : ℝ):ℂ)*Z r +
           Complex.I*((deriv p r : ℝ):ℂ)*deriv Z r))) r := hd
  rw [complexRadialLaplacian, (hex.congr_of_eventuallyEq eq).deriv, eq.eq_of_nhds]
  unfold complexRadialLaplacian
  linear_combination (unitPhase (p r) * ((deriv p r : ℝ) : ℂ)^2 * Z r) * Complex.I_sq

/-- Pullback of the original Hartree equation by an arbitrary real
space-time phase. All new terms are explicit local differential terms. -/
theorem full_residual_spatial_phase (p : ℝ → ℝ → ℝ) (Z : ℝ → ℝ → ℂ)
    (b omega s r : ℝ) (hr : 0<r)
    (hpt : DifferentiableAt ℝ (fun v => p v r) s)
    (hZt : DifferentiableAt ℝ (fun v => Z v r) s)
    (hp : ∀ x, 0<x → DifferentiableAt ℝ (p s) x)
    (hZ : ∀ x, 0<x → DifferentiableAt ℝ (Z s) x)
    (hpp : DifferentiableAt ℝ (deriv (p s)) r)
    (hZZ : DifferentiableAt ℝ (deriv (Z s)) r) :
    complexRadialRenormalizedResidual (fun t x => unitPhase (p t x)*Z t x) b omega s r =
      unitPhase (p s r) * (complexRadialRenormalizedResidual Z b omega s r +
        2*Complex.I*((deriv (p s) r : ℝ):ℂ)*deriv (Z s) r +
        (Complex.I*(((deriv (deriv (p s)) r : ℝ):ℂ)+(2/(r:ℂ))*((deriv (p s) r : ℝ):ℂ)) -
          ((deriv (p s) r : ℝ):ℂ)^2 - ((deriv (fun t => p t r) s : ℝ):ℂ) -
          (b:ℂ)*(r:ℂ)*((deriv (p s) r : ℝ):ℂ))*Z s r) := by
  rw [complexRadialRenormalizedResidual,
    (phase_field_deriv hpt hZt).deriv, spatial_phase_laplacian _ _ hr hp hZ hpp hZZ,
    spatial_unit_nonlinearity _ _ (fun x => norm_phase (p s x))]
  unfold complexRadialRenormalizedResidual complexRadialDilation
  rw [(phase_field_deriv (hp r hr) (hZ r hr)).deriv]
  ring_nf
  simp only [Complex.I_sq]
  ring

#print axioms spatial_unit_hessian
#print axioms spatial_unit_nonlinearity
#print axioms spatial_phase_laplacian
#print axioms full_residual_spatial_phase
end HBL.TypeIIDynamicSelection.GaugePhysical
