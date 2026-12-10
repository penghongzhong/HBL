module
public import HBL.V7.Original29Coordinates
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import all HBL.V7.Original29Coordinates
import all HBL.V7.Original27Localized
import all HBL.V7.Original27Resonance
import all HBL.V7.Original22Frobenius
import all HBL.V7.Original27PowerLog
import all HBL.V7.Original27Bounds

@[expose] public section
noncomputable section
open Set Filter MeasureTheory Complex HBL.V7.Original22 HBL.V7.Original27
open scoped Topology
namespace HBL.V7.Original29

def rcoef (γ : ℝ) (q : ℂ) : ℂ := γ + I*(1/4-q)

/-- Explicit regular solution from the convergent series solving S P = 1. -/
def psi (γ : ℝ) (q : ℂ) (x : ℝ) : ℂ :=
  1 - rcoef γ q * ((x:ℂ)^2 * H γ q 0 0 0 x)
def out (γ : ℝ) (q κ : ℂ) (x : ℝ) : ℂ :=
  phi (shift γ q) x - κ * psi γ q x

theorem nr : Nonres 0 := by
  intro n
  rw [zero_add]
  exact_mod_cast (show 2 + n ≠ 0 by omega)

theorem psi_ode (γ : ℝ) (q : ℂ) : Solves γ q (psi γ q) 0 := by
  let c := rcoef γ q
  let b := P γ q 0
  have he (x : ℝ) (hx : 0 < x) : psi γ q x = 1-c*b x := by
    simp only [psi,c,b,P,base,V_eq 0 hx,cpow_zero,one_mul]
  have hp : Solves γ q b (fun _ => 1) := by
    intro z hz
    have hv := (original27_powerlog γ q 0 nr).2.2 z hz
    have hk := hv.2.2 0
    simpa only [iteratedDeriv_zero, b, cpow_zero] using
      And.intro hk.2.1 (And.intro hk.2.2.1 hv.2.1)
  have h₁ (y : ℝ) (hy : 0 < y) : HasDerivAt (psi γ q) (-(c*deriv b y)) y := by
    apply (((hp y hy).1.hasDerivAt.const_mul c).const_sub 1).congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds hy] with z hz using he z hz
  intro y hy
  obtain ⟨_,h₂,h₃⟩ := hp y hy
  have hh : HasDerivAt (deriv (psi γ q)) (-(c*deriv (deriv b) y)) y := by
    apply (h₂.hasDerivAt.const_mul c).neg.congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds hy] with z hz using (h₁ z hz).deriv
  refine ⟨(h₁ y hy).differentiableAt,hh.differentiableAt,?_⟩
  rw [radialOp,hh.deriv,(h₁ y hy).deriv,he y hy,Pi.zero_apply]
  unfold radialOp at h₃
  unfold c rcoef
  linear_combination -(γ + I*(1/4-q))*h₃

theorem out_jet (γ : ℝ) (q κ : ℂ) {y : ℝ} (hy : 0 < y) :
    HasDerivAt (out γ q κ) (deriv (phi (shift γ q)) y - κ * deriv (psi γ q) y) y :=
  (real_ode γ q y hy).1.hasDerivAt.sub ((psi_ode γ q y hy).1.hasDerivAt.const_mul κ)

theorem out_ode (γ : ℝ) (q κ : ℂ) : Solves γ q (out γ q κ) 0 := by
  intro y hy
  obtain ⟨_,hp,h⟩ := psi_ode γ q y hy
  obtain ⟨_,hf,hf'⟩ := real_ode γ q y hy
  have h₂ : HasDerivAt (deriv (out γ q κ))
      (deriv (deriv (phi (shift γ q))) y - κ * deriv (deriv (psi γ q)) y) y := by
    apply (hf.hasDerivAt.sub (hp.hasDerivAt.const_mul κ)).congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds hy] with z hz using (out_jet γ q κ hz).deriv
  refine ⟨(out_jet γ q κ hy).differentiableAt,h₂.differentiableAt,?_⟩
  rw [radialOp,h₂.deriv,(out_jet γ q κ hy).deriv,out,Pi.zero_apply]
  simp only [radialOp,Pi.zero_apply] at h hf'
  linear_combination hf'-κ*h

theorem psi_limits (γ : ℝ) (q : ℂ) :
    Tendsto (psi γ q) (𝓝[>] 0) (𝓝 1) ∧
    Tendsto (deriv (psi γ q)) (𝓝[>] 0) (𝓝 0) := by
  have h₀ : Tendsto (fun y : ℝ => (y:ℂ)) (𝓝[>] 0) (𝓝 0) := by
    simpa using (Complex.continuous_ofReal.continuousAt (x := (0:ℝ))).tendsto.mono_left
      (nhdsWithin_le_nhds (s := Ioi 0))
  have h (j : ℕ) : Tendsto (H γ q 0 j 0) (𝓝[>] 0) (𝓝 (H γ q 0 j 0 0)) :=
    (H_y γ q 0 j nr 0).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have h₁ (y : ℝ) : HasDerivAt (psi γ q)
      (-(rcoef γ q * ((2*(y:ℂ))*H γ q 0 0 0 y +
        (y:ℂ)^2*(H γ q 0 1 0 y * (2*(y:ℂ)))))) y := by
    have d : HasDerivAt (fun x : ℝ => (x:ℂ)^2) (2*(y:ℂ)) y := by
      simpa using! (((hasDerivAt_id' (y:ℂ)).pow 2).comp_ofReal)
    exact (((d.mul (H_y γ q 0 0 nr y)).const_mul (rcoef γ q)).const_sub 1)
  constructor
  · simpa only [psi,zero_pow (by decide : 2 ≠ 0),zero_mul,mul_zero,sub_zero] using!
      ((((h₀.pow 2).mul (h 0)).const_mul (rcoef γ q)).const_sub 1)
  have hh := (((((h₀.const_mul 2).mul (h 0)).add
    ((h₀.pow 2).mul ((h 1).mul (h₀.const_mul 2)))).const_mul (rcoef γ q)).neg)
  simp only [zero_pow (by decide : 2 ≠ 0),zero_mul,mul_zero,add_zero,neg_zero] at hh
  exact hh.congr' (Eventually.of_forall (fun y => (h₁ y).deriv.symm))
#print axioms psi_ode
#print axioms out_ode
#print axioms psi_limits
end HBL.V7.Original29

