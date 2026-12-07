import HBL.V7.GeneralAffineWeightedSource
import Mathlib.Analysis.Calculus.Deriv.Mul

noncomputable section
open MeasureTheory Set Filter
open scoped ContDiff Topology
namespace HBL.V7.GlobalRealCorrection
open HBL.Modulation.AffineTail

/-- The original half-line nonlocal operator is homogeneous under real
scalar multiplication, including the totalized Bochner integral. -/
theorem nonlocal_const_mul (c : ℝ) (q : ℝ → ℝ) (r : ℝ) :
    nonlocalApply (fun x => c*q x) r = c*nonlocalApply q r := by
  unfold nonlocalApply
  have he : (fun t => hartreeKernel r t*(c*q t)) =
      (fun t => c*(hartreeKernel r t*q t)) := by
    funext t
    ring
  rw [he,integral_const_mul]

theorem hPlus_const_mul (c : ℝ) (q : ℝ → ℝ) (r : ℝ) :
    hPlusApply (fun x => c*q x) r = c*hPlusApply q r := by
  unfold hPlusApply
  rw [deriv_const_mul_field',deriv_const_mul_field,nonlocal_const_mul]
  ring

/-- Superposition for the physical operator on the regularity class
needed by the Fredholm representative. The hypotheses explicitly ensure
linearity of both the second derivative and the nonlocal integral. -/
theorem hPlus_add (q h : ℝ → ℝ) (r : ℝ) (hr : 0 < r)
    (hq : DifferentiableOn ℝ q (Ioi 0)) (hqd : DifferentiableAt ℝ (deriv q) r)
    (hh : DifferentiableOn ℝ h (Ioi 0)) (hhd : DifferentiableAt ℝ (deriv h) r)
    (hiq : IntegrableOn (fun t => hartreeKernel r t*q t) (Ioi 0))
    (hih : IntegrableOn (fun t => hartreeKernel r t*h t) (Ioi 0)) :
    hPlusApply (fun x => q x+h x) r = hPlusApply q r+hPlusApply h r := by
  have hd : deriv (fun x => q x+h x) =ᶠ[𝓝 r] fun x => deriv q x+deriv h x := by
    filter_upwards [Ioi_mem_nhds hr] with x hx
    have hqx := (hq x hx).differentiableAt (isOpen_Ioi.mem_nhds hx)
    have hhx := (hh x hx).differentiableAt (isOpen_Ioi.mem_nhds hx)
    exact (hqx.hasDerivAt.add hhx.hasDerivAt).deriv
  have hdd : deriv (deriv (fun x => q x+h x)) r =
      deriv (deriv q) r+deriv (deriv h) r :=
    hd.deriv_eq.trans (hqd.hasDerivAt.add hhd.hasDerivAt).deriv
  have hnon : nonlocalApply (fun x => q x+h x) r =
      nonlocalApply q r+nonlocalApply h r := by
    unfold nonlocalApply
    simp only [mul_add]
    exact integral_add hiq hih
  unfold hPlusApply
  rw [hdd,hnon]
  ring

/-- Once a unit source solution has been constructed, all real source
parameters have a simultaneous exact solution family. -/
theorem real_correction_family (a : ℝ → ℝ)
    (ha : hPlusApply a =ᵐ[halfLineMeasure] resonanceMinus) :
    ∀ omega : ℝ, hPlusApply (fun r => omega*a r) =ᵐ[halfLineMeasure]
      fun r => omega*resonanceMinus r := by
  intro omega
  filter_upwards [ha] with r hr
  change hPlusApply (fun x => omega*a x) r = omega*resonanceMinus r
  rw [hPlus_const_mul,hr]

/-- The entire correction and its affine and constant tail coordinates
scale together, without a new Fredholm solve for each parameter. -/
theorem real_correction_scaled_tail (a : ℝ → ℝ) (ell d : ℝ)
    (ht : Tendsto (fun r => a r-(-r^2/2+ell*r-5*Real.log r+d))
      atTop (𝓝 0)) (omega : ℝ) :
    Tendsto (fun r => omega*a r-(-omega/2*r^2+(omega*ell)*r-5*omega*Real.log r+omega*d))
      atTop (𝓝 0) := by
  have h := ht.const_mul omega
  apply (show Tendsto (fun r => omega*(a r-(-r^2/2+ell*r-5*Real.log r+d)))
    atTop (𝓝 0) from by simpa only [mul_zero] using h).congr'
  filter_upwards with r
  ring

#print axioms nonlocal_const_mul
#print axioms hPlus_const_mul
#print axioms hPlus_add
#print axioms real_correction_family
#print axioms real_correction_scaled_tail
end HBL.V7.GlobalRealCorrection
