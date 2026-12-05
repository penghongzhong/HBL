import HBL.V7.PhaseCorrectionSmooth
import HBL.V7.PhaseCorrectionGrowth
import HBL.PhysicalRadial3Gradient
import Mathlib.Tactic

/-!
Physical three-dimensional gradient exclusion and the exact radial
Schrodinger equation for the explicit first phase correction.
No assumption of a finite-energy profile or of a Sobolev realization
is used to obtain the nonintegrability result.
-/
noncomputable section
open Set MeasureTheory
open scoped ENNReal ContDiff
namespace HBL.V7.Phase
open HBL.Modulation.Monopole

theorem Bregular_physical_gradient_not_memLp (β : ℝ) (hβ : β ≠ 0) :
    ¬ MemLp (fun x : PhysicalRadialSpace3 =>
      fderiv ℝ (fun y : PhysicalRadialSpace3 => Bregular β ‖y‖) x)
      2 (volume : Measure PhysicalRadialSpace3) := by
  intro hm
  have hi := (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).1 hm
  have h1 : ContDiff ℝ 1 (Bregular β) :=
    (Bregular_smooth β).of_le (by simp)
  have he : (fun x : PhysicalRadialSpace3 =>
      ‖fderiv ℝ (fun y : PhysicalRadialSpace3 => Bregular β ‖y‖) x‖^2)
      =ᵐ[(volume : Measure PhysicalRadialSpace3)]
        fun x => (deriv (Bregular β) ‖x‖)^2 := by
    have hn : ∀ᵐ x : PhysicalRadialSpace3 ∂(volume : Measure PhysicalRadialSpace3),
        x ≠ 0 := by simp [ae_iff]
    filter_upwards [hn] with x hx
    exact physicalRadial3_radial_fderiv_norm_sq (Bregular β) h1 x hx
  have hrad := hi.congr he
  have hdim : Module.finrank ℝ PhysicalRadialSpace3 = 3 := by
    simp [PhysicalRadialSpace3]
  have hpolar := (MeasureTheory.integrable_fun_norm_addHaar
    (μ := (volume : Measure PhysicalRadialSpace3))
    (f := fun r : ℝ => (deriv (Bregular β) r)^2)).1 hrad
  exact Bregular_radial_energy_diverges β hβ (by simpa [hdim,smul_eq_mul] using hpolar)

def Wphysical (r : ℝ) : ℝ := (root r)⁻¹

def LminusRadial (f : ℝ → ℝ) (r : ℝ) : ℝ :=
  -deriv (deriv f) r - 2/r*deriv f r - pot r*f r

def scaleDerivative (f : ℝ → ℝ) (r : ℝ) : ℝ :=
  (1/2)*f r+r*deriv f r

theorem Wphysical_deriv (r : ℝ) :
    HasDerivAt Wphysical (-r/(root r)^3) r := by
  have h := (root_deriv r).inv (root_pos r).ne'
  change HasDerivAt Wphysical (-(r/root r)/(root r)^2) r at h
  convert h using 1
  field_simp [(root_pos r).ne']

theorem scalingSource_physical (r : ℝ) :
    scalingSource r = r*scaleDerivative Wphysical r := by
  rw [scaleDerivative,(Wphysical_deriv r).deriv]
  unfold scalingSource Wphysical
  field_simp [(root_pos r).ne']
  rw [root_sq]
  ring

theorem radial_operator_conjugation (f : ℝ → ℝ) (hf : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f)
    (r : ℝ) (hr : 0 < r) :
    Hminus (fun x => x*f x) r = r*LminusRadial f r := by
  have h1 : Differentiable ℝ f := hf.differentiable (by simp)
  have hderiv : Differentiable ℝ (deriv f) := by
    have hc : ContDiff ℝ ((1 : WithTop ℕ∞) + 1) f := hf.of_le (by simp)
    have hd : ContDiff ℝ 1 (deriv f) := hc.deriv'
    exact hd.differentiable (by norm_num)
  have hfirst (x : ℝ) : HasDerivAt (fun y : ℝ => y*f y)
      (f x+x*deriv f x) x := by
    have h := (hasDerivAt_id x).mul (h1 x).hasDerivAt
    change HasDerivAt (fun y : ℝ => y*f y)
      (1*f x+x*deriv f x) x at h
    simpa only [one_mul] using h
  have hfun : deriv (fun x : ℝ => x*f x) = fun x => f x+x*deriv f x :=
    funext fun x => (hfirst x).deriv
  have hsec : HasDerivAt (fun x : ℝ => f x+x*deriv f x)
      (2*deriv f r+r*deriv (deriv f) r) r := by
    have h := (h1 r).hasDerivAt.add ((hasDerivAt_id r).mul (hderiv r).hasDerivAt)
    change HasDerivAt (fun x : ℝ => f x+x*deriv f x)
      (deriv f r+(1*deriv f r+r*deriv (deriv f) r)) r at h
    convert h using 1
    ring
  unfold Hminus LminusRadial
  rw [hfun,hsec.deriv]
  field_simp [hr.ne']
  ring

theorem Bregular_radial_equation (β r : ℝ) (hr : 0 < r) :
    LminusRadial (Bregular β) r = β*scaleDerivative Wphysical r := by
  have h := Bregular_conjugated_equation β r hr
  rw [radial_operator_conjugation (Bregular β) (Bregular_smooth β) r hr,
      scalingSource_physical] at h
  apply mul_left_cancel₀ hr.ne'
  linear_combination h

#print axioms Bregular_physical_gradient_not_memLp
#print axioms scalingSource_physical
#print axioms radial_operator_conjugation
#print axioms Bregular_radial_equation
end HBL.V7.Phase
