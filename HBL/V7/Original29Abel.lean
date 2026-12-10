module
public import HBL.V7.Original29Frame
public import HBL.V7.Original29Transfer
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import all HBL.V7.Original29Coordinates
import all HBL.V7.Original27Localized
import all HBL.V7.Original27Resonance
import all HBL.V7.Original22Frobenius

@[expose] public section
noncomputable section
open Set Filter MeasureTheory Complex HBL.V7.Original22 HBL.V7.Original27
open scoped Topology
namespace HBL.V7.Original29

def gauge (x : ℝ) : ℂ := (x:ℂ)^2 * Complex.exp (I/4*(x:ℂ)^2)

theorem gauge_deriv {x : ℝ} (hx : 0 < x) :
    HasDerivAt gauge (drift x*gauge x) x := by
  have hn : (x:ℂ) ≠ 0 := ofReal_ne_zero.mpr hx.ne'
  have d : HasDerivAt (fun t : ℝ => (t:ℂ)^2) (2*(x:ℂ)) x := by
    simpa using! (((hasDerivAt_id' (x:ℂ)).pow 2).comp_ofReal)
  apply (d.mul (d.const_mul (I/4)).cexp).congr_deriv
  unfold gauge drift
  field_simp
  ring

theorem singular_diff_limit (a : ℂ) :
    Tendsto (fun y : ℝ => (y:ℂ)^2 * deriv (phi a) y) (𝓝[>] 0) (𝓝 (-1)) := by
  have h := coeff_majorant a
  have hs : Tendsto (fun y : ℝ => (y:ℂ)^2) (𝓝[>] 0) (𝓝 (0:ℂ)) := by
    have ht : Tendsto (fun y : ℝ => (y:ℂ)) (𝓝[>] 0) (𝓝 ((0:ℝ):ℂ)) :=
      Complex.continuous_ofReal.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    simpa using ht.pow 2
  have hd := (h.diff.derivative 0).continuousAt.tendsto.comp hs
  have ht := (h.derivative 0).continuousAt.tendsto.comp hs
  have he := (hs.mul (hd.const_mul 2)).sub ht
  have h₀ : series (coeff a) 0 = 1 := series_zero h
  rw [h₀,zero_mul,zero_sub] at he
  apply he.congr'
  filter_upwards [self_mem_nhdsWithin] with y hy
  have hn : (y:ℂ) ≠ 0 := ofReal_ne_zero.mpr (ne_of_gt (show 0 < y from hy))
  have h₁ : HasDerivAt (phi a) (branchDeriv a y) y := (complex_first a y hn).comp_ofReal
  simp only [Function.comp_apply,h₁.deriv,branchDeriv]
  field_simp

theorem W_limit (γ : ℝ) (q κ : ℂ) :
    Tendsto (fun x => gauge x * W (psi γ q) (out γ q κ) x) (𝓝[>] 0) (𝓝 (-1)) := by
  have ht : Tendsto (fun y : ℝ => (y:ℂ)) (𝓝[>] 0) (𝓝 ((0:ℝ):ℂ)) :=
    Complex.continuous_ofReal.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  rw [ofReal_zero] at ht
  have hp := psi_limits γ q
  have hs := singular_diff_limit (shift γ q)
  have h₀ := (normalized_limits (shift γ q)).1
  have h := (Complex.continuous_exp.continuousAt.tendsto.comp
    ((ht.pow 2).const_mul (I/4))).mul
    ((hp.1.mul hs).sub ((ht.mul hp.2).mul h₀))
  simp only [zero_pow (by decide : 2 ≠ 0),zero_mul,mul_zero,exp_zero,one_mul,sub_zero] at h
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with y hy
  simp only [gauge,W,(out_jet γ q κ (show 0 < y from hy)).deriv,out,Function.comp_apply]
  ring

theorem abel (γ : ℝ) (q κ : ℂ) (x : ℝ) (hx : 0 < x) :
    gauge x * W (psi γ q) (out γ q κ) x = -1 := by
  let f (y : ℝ) := gauge y * W (psi γ q) (out γ q κ) y
  have d (y : ℝ) (hy : 0 < y) : HasDerivAt f 0 y := by
    apply ((gauge_deriv hy).mul (W_derivative (psi_ode γ q) (out_ode γ q κ) hy)).congr_deriv
    simp only [Pi.zero_apply]
    ring
  have hc : ∀ᶠ y in 𝓝[>] (0:ℝ), f y = f x := by
    filter_upwards [self_mem_nhdsWithin] with y hy
    exact isOpen_Ioi.is_const_of_deriv_eq_zero isPreconnected_Ioi
      (fun z hz => (d z hz).differentiableAt.differentiableWithinAt)
      (fun z hz => (d z hz).deriv) hy hx
  have hm : Tendsto f (𝓝[>] (0:ℝ)) (𝓝 (f x)) :=
    tendsto_const_nhds.congr' (hc.mono (fun _ hy => hy.symm))
  exact tendsto_nhds_unique hm (W_limit γ q κ)

theorem frame (γ : ℝ) (q κ : ℂ) : Pair γ q (psi γ q) (out γ q κ) := by
  refine ⟨psi_ode γ q,out_ode γ q κ,?_⟩
  intro y hy he
  have h := abel γ q κ y hy
  rw [he,mul_zero] at h
  exact (neg_ne_zero.mpr one_ne_zero) h.symm

theorem original29_inversion (γ : ℝ) (q κ : ℂ) {ι : Type*} (s : Finset ι)
    (a σ : ι → ℂ) (l : ι → ℕ) (G G_reg ζ : Row) (r : ℝ) (hr : 0 < r)
    (hz : Twice ζ)
    (hone : ∀ y : ℝ, 0 < y → y < r → ζ y = 1)
    (hzero : ∀ y : ℝ, 2 ≤ y → ζ y = 0)
    (hnear : ∀ y : ℝ, 0 < y → y < r →
      G y = (∑ i ∈ s, a i * ((y:ℂ)^(σ i) * (Real.log y : ℂ)^(l i))) + G_reg y) :
    let p := psi γ q
    let o := out γ q κ
    Pair γ q p o ∧
    (∀ y : ℝ, 0 < y → gauge y * W p o y = -1) ∧
    ∃ P : Row, Twice P ∧
      (∀ y : ℝ, 0 < y → radialOp γ q P y =
        ∑ i ∈ s, a i * ((y:ℂ)^(σ i) * (Real.log y : ℂ)^(l i))) ∧
      (∀ y : ℝ, 0 < y → y < r → corrected γ q G ζ P y = G_reg y) ∧
      (∀ y : ℝ, 2 < y → corrected γ q G ζ P y = G y) ∧
      (Data p o (corrected γ q G ζ P) →
        let F := full γ q p o G ζ P
        Solves γ q F G ∧ Normal p o (fun x => F x - ζ x*P x) ∧
        (∀ f : Row, Solves γ q f G → Normal p o (fun x => f x - ζ x*P x) →
          EqOn f F (Ioi 0)) ∧
        ∀ y : ℝ, 2 ≤ y → F y = green p o (corrected γ q G ζ P) y) :=
  ⟨frame γ q κ,abel γ q κ,finite_green (frame γ q κ) s a σ l G G_reg ζ r hr hz hone hzero hnear⟩

#print axioms abel
#print axioms frame
#print axioms original29_inversion
end HBL.V7.Original29

