import HBL.MonopoleComplexResidual
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Tactic

/-! Exact Hamiltonian equation for the chirped error between an unforced
Hartree solution and a prescribed moving reference. All nonlinearities are
computed by the original radial Riesz integral. -/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace HBL.TypeIIDynamicSelection.QuadraticLensDynamics
open HBL.Modulation.Monopole

def phase (b r : ℝ) : ℂ := Complex.exp (Complex.I * ((b*r^2/4 : ℝ) : ℂ))
def rotate (b : ℝ → ℝ) (u : ℝ → ℝ → ℂ) (s r : ℝ) := phase (b s) r * u s r

private theorem phase_norm (b r : ℝ) : ‖phase b r‖ = 1 := by
  rw [phase, mul_comm, Complex.norm_exp_ofReal_mul_I]

private theorem spatial_phase (b r : ℝ) :
    HasDerivAt (phase b) (phase b r * (Complex.I*b*r/2)) r := by
  have h := (((((hasDerivAt_id r).pow 2).const_mul b).div_const 4).ofReal_comp.const_mul Complex.I).cexp
  apply h.congr_deriv
  simp only [phase, Nat.cast_ofNat, Nat.reduceSub, pow_one, Complex.ofReal_div,
    Complex.ofReal_mul, Pi.pow_apply, id_eq, Complex.ofReal_ofNat, mul_one]
  push_cast
  ring

private theorem time_phase {b : ℝ → ℝ} {s db : ℝ} (hb : HasDerivAt b db s) (r : ℝ) :
    HasDerivAt (fun t => phase (b t) r) (phase (b s) r * (Complex.I*db*r^2/4)) s := by
  have h := (((hb.mul_const (r^2)).div_const 4).ofReal_comp.const_mul Complex.I).cexp
  apply h.congr_deriv
  dsimp [phase]
  push_cast
  ring

private theorem phase_nonlinearity (b r : ℝ) (u : ℝ → ℂ) :
    complexRadialHartreeNonlinearity (fun x => phase b x * u x) r =
      phase b r * complexRadialHartreeNonlinearity u r := by
  simp only [complexRadialHartreeNonlinearity, norm_mul, phase_norm, one_mul]
  ring

private theorem spatial_second (b : ℝ) {u : ℝ → ℂ} {r : ℝ} (hr : 0 < r)
    (hu : ∀ x, 0 < x → DifferentiableAt ℝ u x) (h2 : DifferentiableAt ℝ (deriv u) r) :
    complexRadialLaplacian (fun x => phase b x * u x) r =
      phase b r * (complexRadialLaplacian u r + Complex.I*b*r*deriv u r +
        (3*Complex.I*b/2 - b^2*(r:ℂ)^2/4)*u r) := by
  let p : ℝ → ℂ := fun x => Complex.I*b*x/2
  have pp : HasDerivAt p (Complex.I*b/2) r := by
    have h := (((hasDerivAt_id r).ofReal_comp.const_mul (Complex.I*b)).div_const 2)
    simpa only [p,id_eq,Complex.ofReal_one,mul_one] using h
  let F := fun x => phase b x * u x
  have hF (x : ℝ) (hx : 0 < x) : HasDerivAt F
      (phase b x * p x * u x + phase b x * deriv u x) x :=
    (spatial_phase b x).mul (hu x hx).hasDerivAt
  have hnear : deriv F =ᶠ[𝓝 r] fun x => phase b x * p x * u x + phase b x * deriv u x := by
    filter_upwards [Ioi_mem_nhds hr] with x hx
    exact (hF x hx).deriv
  have hD := ((((spatial_phase b r).mul pp).mul (hu r hr).hasDerivAt).add
    ((spatial_phase b r).mul h2.hasDerivAt)).congr_of_eventuallyEq hnear
  change complexRadialLaplacian F r = _
  rw [complexRadialLaplacian,hD.deriv,(hF r hr).deriv,complexRadialLaplacian]
  simp only [p,Pi.mul_apply]
  have hrs : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  field_simp
  ring_nf
  rw [Complex.I_sq]
  ring

/-- Conjugation of the entire renormalized operator by the moving quadratic
phase. In particular the potential is multiplied by the chirped field itself. -/
theorem conjugated_residual {b : ℝ → ℝ} {s db r : ℝ} (hb : HasDerivAt b db s)
    (hr : 0 < r) (u : ℝ → ℝ → ℂ) (ht : DifferentiableAt ℝ (fun t => u t r) s)
    (hspace : ∀ x, 0 < x → DifferentiableAt ℝ (u s) x)
    (h2 : DifferentiableAt ℝ (deriv (u s)) r) :
    Complex.I * deriv (fun t => rotate b u t r) s + complexRadialLaplacian (rotate b u s) r +
      complexRadialHartreeNonlinearity (rotate b u s) r +
      (((db+(b s)^2)/4 : ℝ) : ℂ)*(r:ℂ)^2*rotate b u s r - Complex.I*b s*rotate b u s r =
    phase (b s) r * complexRadialRenormalizedResidual u (b s) 0 s r := by
  have hP := ((time_phase hb r).mul ht.hasDerivAt).deriv
  change deriv (fun t => rotate b u t r) s = _ at hP
  have hL : complexRadialLaplacian (rotate b u s) r = _ := spatial_second (b s) hr hspace h2
  have hN : complexRadialHartreeNonlinearity (rotate b u s) r = _ := phase_nonlinearity (b s) r (u s)
  rw [hP,hL,hN]
  simp only [rotate,
    complexRadialRenormalizedResidual, complexRadialDilation, Complex.ofReal_zero, zero_mul, add_zero]
  push_cast
  ring_nf
  rw [Complex.I_sq]
  ring

def clockB (s : ℝ) := 2 / (3*s)
def trap (s : ℝ) := 1 / (18*s^2)

private theorem clock_jet {s : ℝ} (hs : 0 < s) :
    HasDerivAt clockB (-2/(3*s^2)) s ∧ ((-2/(3*s^2)) + (clockB s)^2)/4 = -trap s := by
  have h := (hasDerivAt_const s (2:ℝ)).div ((hasDerivAt_id s).const_mul 3) (by positivity)
  constructor
  · apply h.congr_deriv
    simp only [id_eq]
    field_simp
    ring
  · unfold clockB trap
    field_simp
    ring

/-- The actual Hamiltonian on the rotating error, including the full
nonlinear potential of both states and the positive quadratic trap. -/
def errorHamiltonian (v g : ℝ → ℂ) (s r : ℝ) : ℂ :=
  -complexRadialLaplacian g r -
    (complexRadialHartreeNonlinearity (fun x => v x + g x) r - complexRadialHartreeNonlinearity v r) +
    (trap s : ℂ)*(r:ℂ)^2*g r

private theorem lap_sub (f g : ℝ → ℂ) {r : ℝ} (hr : 0 < r)
    (hf : ∀ x, 0 < x → DifferentiableAt ℝ f x) (hg : ∀ x, 0 < x → DifferentiableAt ℝ g x)
    (hf2 : DifferentiableAt ℝ (deriv f) r) (hg2 : DifferentiableAt ℝ (deriv g) r) :
    complexRadialLaplacian (fun x => f x-g x) r = complexRadialLaplacian f r-complexRadialLaplacian g r := by
  have hnear : deriv (fun x => f x - g x) =ᶠ[𝓝 r] (fun x => deriv f x - deriv g x) := by
    filter_upwards [Ioi_mem_nhds hr] with x hx
    exact ((hf x hx).hasDerivAt.sub (hg x hx).hasDerivAt).deriv
  rw [complexRadialLaplacian, ((hf2.hasDerivAt.sub hg2.hasDerivAt).congr_of_eventuallyEq hnear).deriv,
    hnear.eq_of_nhds, complexRadialLaplacian, complexRadialLaplacian]
  ring

private theorem rotate_smooth {u : ℝ → ℝ → ℂ} {s : ℝ} (hu : ContDiffOn ℝ 2 (u s) (Ioi 0)) :
    ContDiffOn ℝ 2 (rotate clockB u s) (Ioi 0) := by
  apply ContDiffOn.mul _ hu
  unfold phase
  change ContDiffOn ℝ 2 (fun x : ℝ => Complex.exp (Complex.I * Complex.ofRealCLM (clockB s * x^2 / 4))) (Ioi 0)
  fun_prop

/-- Exact finite-time error equation for an unforced Hartree flow versus an
arbitrary reference, on the quadratic clock. No estimate on the error is used.
The only forcing is the actual residual of that reference. -/
theorem finite_flow_error_equation (u U : ℝ → ℝ → ℂ) {s r : ℝ} (hs : 0 < s) (hr : 0 < r)
    (ht : DifferentiableAt ℝ (fun t => u t r) s) (hT : DifferentiableAt ℝ (fun t => U t r) s)
    (hu : ContDiffOn ℝ 2 (u s) (Ioi 0)) (hU : ContDiffOn ℝ 2 (U s) (Ioi 0))
    (hPDE : complexRadialRenormalizedResidual u (clockB s) 0 s r = 0) :
    let v := rotate clockB U
    let g := fun t x => rotate clockB u t x - v t x
    deriv (fun t => g t r) s = -Complex.I * errorHamiltonian (v s) (g s) s r +
      (clockB s : ℂ) * g s r + Complex.I * phase (clockB s) r *
        complexRadialRenormalizedResidual U (clockB s) 0 s r := by
  dsimp only
  obtain ⟨hclock,htrap⟩ := clock_jet hs
  have d {v : ℝ → ℂ} (hv : ContDiffOn ℝ 2 v (Ioi 0)) (x : ℝ) (hx : 0 < x) :
      DifferentiableAt ℝ v x := ((hv.contDiffAt (Ioi_mem_nhds hx)).differentiableAt (by norm_num))
  have d2 {v : ℝ → ℂ} (hv : ContDiffOn ℝ 2 v (Ioi 0)) :
      DifferentiableAt ℝ (deriv v) r := by
    exact ((hv.deriv_of_isOpen isOpen_Ioi (m:=1) (by norm_num)).contDiffAt (Ioi_mem_nhds hr)).differentiableAt (by norm_num)
  have h1 := conjugated_residual hclock hr u ht (d hu) (d2 hu)
  have h2 := conjugated_residual hclock hr U hT (d hU) (d2 hU)
  rw [hPDE,mul_zero,htrap,Complex.ofReal_neg] at h1
  rw [htrap,Complex.ofReal_neg] at h2
  have hr1 := rotate_smooth hu
  have hr2 := rotate_smooth hU
  have hdt1 := (time_phase hclock r).mul ht.hasDerivAt
  have hdt2 := (time_phase hclock r).mul hT.hasDerivAt
  change deriv (fun t => rotate clockB u t r - rotate clockB U t r) s = _
  rw [show deriv (fun t => rotate clockB u t r - rotate clockB U t r) s =
    deriv (fun t => rotate clockB u t r) s - deriv (fun t => rotate clockB U t r) s by
      exact deriv_sub hdt1.differentiableAt hdt2.differentiableAt]
  unfold errorHamiltonian
  rw [lap_sub _ _ hr (d hr1) (d hr2) (d2 hr1) (d2 hr2)]
  simp only [add_sub_cancel]
  linear_combination (norm := ring_nf) (-Complex.I)*h1 + Complex.I*h2 +
    (deriv (fun t => rotate clockB u t r) s - deriv (fun t => rotate clockB U t r) s -
      rotate clockB u s r * clockB s + rotate clockB U s r * clockB s)*Complex.I_sq

/-- The real work of the Hamiltonian part is zero pointwise. Substitution
into the actual error dynamics leaves exactly the dilation and residual terms. -/
theorem error_power (u U : ℝ → ℝ → ℂ) {s r : ℝ} (hs : 0 < s) (hr : 0 < r)
    (ht : DifferentiableAt ℝ (fun t => u t r) s) (hT : DifferentiableAt ℝ (fun t => U t r) s)
    (hu : ContDiffOn ℝ 2 (u s) (Ioi 0)) (hU : ContDiffOn ℝ 2 (U s) (Ioi 0))
    (hPDE : complexRadialRenormalizedResidual u (clockB s) 0 s r = 0) :
    let v := rotate clockB U
    let g := fun t x => rotate clockB u t x - v t x
    let H := errorHamiltonian (v s) (g s) s r
    let f := Complex.I * phase (clockB s) r * complexRadialRenormalizedResidual U (clockB s) 0 s r
    (star H * deriv (fun t => g t r) s).re = clockB s * (star H * g s r).re + (star H*f).re := by
  dsimp only
  rw [finite_flow_error_equation u U hs hr ht hT hu hU hPDE]
  generalize errorHamiltonian _ _ s r = H
  generalize Complex.I * phase (clockB s) r * complexRadialRenormalizedResidual U (clockB s) 0 s r = f
  simp only [Complex.add_re, Complex.mul_re, Complex.add_im, Complex.mul_im,
    Complex.star_def, Complex.conj_re, Complex.conj_im, Complex.neg_re,
    Complex.neg_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
  ring

#print axioms error_power
#print axioms conjugated_residual
#print axioms finite_flow_error_equation
end HBL.TypeIIDynamicSelection.QuadraticLensDynamics
