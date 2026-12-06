import HBL.V7.MultipolePhysicalZero
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Tactic

/-!
All angular multipole modes, including n=0, are handled explicitly.
Uniform convergence of the full Euler differentiated series holds on
every set bounded away from M=0 and from the diagonal ratio 1.
-/
noncomputable section
open Set Filter Topology
namespace HBL.V7.TwoRadius
open HBL.V7.Multipole HBL.V7.EulerTail

def mode (j l n : ℕ) (z : ℝ) : ℝ :=
  coeff n*(-(2*(n:ℝ)+2))^j*(2*(n:ℝ))^l*z^(2*n)

theorem mode_succ (j l k : ℕ) :
    mode j l (k+1) = fun z => term 0 j l z k := by
  funext z
  unfold mode term coeff nIndex
  rw [show 0+1+k = k+1 by omega]

theorem mode_zero (j l : ℕ) :
    mode j l 0 = fun _ : ℝ => (-(2:ℝ))^j*(0:ℝ)^l := by
  funext z
  simp [mode,coeff]

theorem mode_diff (j l n : ℕ) (z : ℝ) :
    DifferentiableAt ℝ (mode j l n) z := by
  cases n with
  | zero => rw [mode_zero]; exact differentiableAt_const _
  | succ k =>
    rw [mode_succ]
    exact (term_hasDerivAt 0 j l k z).differentiableAt

theorem mode_right (j l n : ℕ) (z : ℝ) :
    EulerRight (mode j l n) z = mode j (l+1) n z := by
  cases n with
  | zero =>
    rw [mode_zero,mode_zero]
    unfold EulerRight
    rw [deriv_const]
    simp
  | succ k =>
    rw [mode_succ,mode_succ]
    unfold EulerRight
    rw [(term_hasDerivAt 0 j l k z).deriv]
    exact term_euler_right 0 j l k z

theorem mode_left (j l n : ℕ) (z : ℝ) :
    EulerLeft (mode j l n) z = mode (j+1) l n z := by
  cases n with
  | zero =>
    rw [mode_zero,mode_zero]
    unfold EulerLeft
    rw [deriv_const,pow_succ]
    ring
  | succ k =>
    rw [mode_succ,mode_succ]
    unfold EulerLeft
    rw [(term_hasDerivAt 0 j l k z).deriv]
    exact term_euler_left 0 j l k z

def modeBound (j l : ℕ) (θ : ℝ) : ℕ → ℝ
  | 0 => |(-(2:ℝ))^j*(0:ℝ)^l|
  | k+1 => weight 0 (j+l) θ k

theorem modeBound_summable (j l : ℕ) (θ : ℝ)
    (hθ : 0 < θ) (hθ1 : θ < 1) :
    Summable (modeBound j l θ) := by
  apply (summable_nat_add_iff 1).1
  exact weight_summable 0 (j+l) θ hθ hθ1

theorem mode_bound (j l n : ℕ) (θ z : ℝ)
    (hθ : 0 < θ) (hθ1 : θ < 1) (hz : |z| ≤ θ) :
    ‖mode j l n z‖ ≤ modeBound j l θ n := by
  cases n with
  | zero =>
    rw [mode_zero]
    exact le_of_eq (Real.norm_eq_abs _)
  | succ k =>
    rw [mode_succ,term_norm_abs]
    have hpow : |z|^(2*(0:ℕ)+2) ≤ 1 :=
      pow_le_one₀ (abs_nonneg z) (hz.trans hθ1.le)
    have h := term_bound 0 j l |z| θ (abs_nonneg z) hz k
    have h' := mul_le_mul_of_nonneg_right hpow
      (weight_nonneg 0 (j+l) θ hθ.le k)
    rw [one_mul] at h'
    exact h.trans h'

theorem mode_lift_right (j l n : ℕ) (M m : ℝ) (hM : M ≠ 0) :
    rightEuler (lift (mode j l n)) M m = lift (mode j (l+1) n) M m := by
  rw [rightEuler_lift _ _ _ hM (mode_diff j l n (m/M))]
  unfold lift
  rw [mode_right]

theorem mode_lift_left (j l n : ℕ) (M m : ℝ) (hM : M ≠ 0) :
    leftEuler (lift (mode j l n)) M m = lift (mode (j+1) l n) M m := by
  rw [leftEuler_lift _ _ _ hM (mode_diff j l n (m/M))]
  unfold lift
  rw [mode_left]

theorem full_mode_uniform (j l : ℕ) (δ θ : ℝ)
    (hδ : 0 < δ) (hθ : 0 < θ) (hθ1 : θ < 1) :
    TendstoUniformlyOn
      (fun s : Finset ℕ => fun x : ℝ × ℝ =>
        ∑ n ∈ s,lift (mode j l n) x.1 x.2)
      (fun x : ℝ × ℝ => ∑' n : ℕ,lift (mode j l n) x.1 x.2)
      atTop {x | δ ≤ x.1 ∧ |x.2/x.1| ≤ θ} := by
  let A := 4*Real.pi*(δ⁻¹)^2
  have hs := (modeBound_summable j l θ hθ hθ1).mul_left A
  apply tendstoUniformlyOn_tsum hs
  intro n x hx
  have hM : 0 < x.1 := hδ.trans_le hx.1
  have hi := (inv_le_inv₀ hM hδ).2 hx.1
  have hpow := pow_le_pow_left₀ (inv_nonneg.mpr hM.le) hi 2
  have hA : 0 ≤ 4*Real.pi*(x.1⁻¹)^2 := by positivity
  have hB := mode_bound j l n θ (x.2/x.1) hθ hθ1 hx.2
  have hB0 : 0 ≤ modeBound j l θ n := (norm_nonneg _).trans hB
  unfold lift
  rw [norm_mul,Real.norm_of_nonneg hA]
  exact mul_le_mul (mul_le_mul_of_nonneg_left hpow (by positivity))
    hB (norm_nonneg _) (by unfold A; positivity)

#print axioms mode_right
#print axioms mode_left
#print axioms mode_lift_right
#print axioms mode_lift_left
#print axioms full_mode_uniform
end HBL.V7.TwoRadius
