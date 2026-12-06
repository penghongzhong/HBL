import HBL.V7.MultipoleEulerMajorant
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic

/-!
Identify the repeated Euler derivatives of the shifted multipole tail
with their genuinely differentiated convergent series.  The two Euler
operators act on the normalized ratio profile: z d/dz and -2-z d/dz.
-/
noncomputable section
open Set Filter Topology
namespace HBL.V7.EulerTail

def tailSeries (N j l : ℕ) (z : ℝ) : ℝ :=
  ∑' k, term N j l z k

def derivativeTerm (N j l k : ℕ) (z : ℝ) : ℝ :=
  let n := (nIndex N k : ℝ)
  (1/(2*n+1))*(-(2*n+2))^j*(2*n)^l*
    (2*n)*z^(2*nIndex N k-1)

theorem term_hasDerivAt (N j l k : ℕ) (z : ℝ) :
    HasDerivAt (fun z => term N j l z k) (derivativeTerm N j l k z) z := by
  let n := (nIndex N k : ℝ)
  let a := (1/(2*n+1))*(-(2*n+2))^j*(2*n)^l
  have h := (hasDerivAt_pow (2*nIndex N k) z).const_mul a
  change HasDerivAt (fun y : ℝ => a*y^(2*nIndex N k))
    (a*(2*n)*z^(2*nIndex N k-1)) z
  convert h using 1
  unfold n
  push_cast
  ring

theorem derivativeTerm_bound (N j l k : ℕ) (z θ : ℝ)
    (hθ : 0 < θ) (hθ1 : θ < 1) (hz : 0 ≤ z) (hzθ : z ≤ θ) :
    ‖derivativeTerm N j l k z‖ ≤ weight N (j+l+1) θ k := by
  let n := (nIndex N k : ℝ)
  have hn : 0 ≤ n := by unfold n; positivity
  have hc : 0 ≤ 1/(2*n+1) := by positivity
  have hc1 : 1/(2*n+1) ≤ 1 := by
    rw [div_le_iff₀ (by positivity)]
    linarith
  have hj : 0 ≤ (2*n+2)^j := by positivity
  have hl : 0 ≤ (2*n)^l := by positivity
  have hsmall : (2*n)^l ≤ (2*n+2)^l :=
    pow_le_pow_left₀ (by positivity) (by linarith) _
  have hcoeff : (1/(2*n+1))*(2*n+2)^j*(2*n)^l*(2*n) ≤
      (2*n+2)^(j+l+1) := by
    rw [pow_succ,pow_add]
    calc
      _ ≤ 1*(2*n+2)^j*(2*n)^l*(2*n) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc1 hj) hl)
          (by positivity)
      _ = (2*n+2)^j*(2*n)^l*(2*n) := by ring
      _ ≤ (2*n+2)^j*(2*n+2)^l*(2*n+2) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hsmall hj)
          (by linarith) (by positivity) (by positivity)
  have hexp : 2*nIndex N k-1 = 2*k+(2*N+1) := by unfold nIndex; omega
  have hzpow : z^(2*nIndex N k-1) ≤ θ^(2*k) := by
    rw [hexp,pow_add]
    have h₁ : z^(2*k) ≤ θ^(2*k) := pow_le_pow_left₀ hz hzθ _
    have hz1 : z^(2*N+1) ≤ 1 := pow_le_one₀ hz (hzθ.trans hθ1.le)
    simpa only [mul_one] using mul_le_mul h₁ hz1 (by positivity) (by positivity)
  unfold derivativeTerm weight
  change ‖(1/(2*n+1))*(-(2*n+2))^j*(2*n)^l*(2*n)*z^(2*nIndex N k-1)‖ ≤ _
  simp only [norm_mul,norm_pow,norm_neg,Real.norm_eq_abs,
    abs_of_nonneg hc,abs_of_nonneg (by positivity : 0 ≤ 2*n+2),
    abs_of_nonneg hn,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2),abs_of_nonneg hz]
  have he : 2*n+2 = 2*((k+N+2:ℕ):ℝ) := by
    unfold n nIndex
    push_cast
    ring
  calc
    _ ≤ (2*n+2)^(j+l+1)*θ^(2*k) :=
      mul_le_mul hcoeff hzpow (by positivity) (by positivity)
    _ = (2*((k+N+2:ℕ):ℝ))^(j+l+1)*θ^(2*k) := by rw [he]

theorem term_euler_right (N j l k : ℕ) (z : ℝ) :
    z*derivativeTerm N j l k z = term N j (l+1) z k := by
  dsimp only [derivativeTerm,term]
  have hp : 2*nIndex N k-1+1 = 2*nIndex N k := by unfold nIndex; omega
  have hzpow : z^(2*nIndex N k) = z^(2*nIndex N k-1)*z :=
    (congrArg (fun m : ℕ => z^m) hp).symm.trans (pow_succ z _)
  rw [pow_succ (2*(nIndex N k:ℝ)) l,hzpow]
  ring

theorem term_euler_left (N j l k : ℕ) (z : ℝ) :
    -2*term N j l z k-z*derivativeTerm N j l k z =
      term N (j+1) l z k := by
  rw [term_euler_right]
  dsimp only [term]
  rw [pow_succ (2*(nIndex N k:ℝ)) l,pow_succ (-(2*(nIndex N k:ℝ)+2)) j]
  ring

theorem tail_hasDerivAt (N j l : ℕ) (z : ℝ) (hz : 0 < z) (hz1 : z < 1) :
    HasDerivAt (tailSeries N j l) (∑' k,derivativeTerm N j l k z) z := by
  let θ := (1+z)/2
  have hθ : 0 < θ := by dsimp [θ]; linarith
  have hθ1 : θ < 1 := by dsimp [θ]; linarith
  have hzθ : z < θ := by dsimp [θ]; linarith
  have hu := weight_summable N (j+l+1) θ hθ hθ1
  obtain ⟨C,hC,hbound⟩ := shiftedEulerTail_bound N j l θ hθ hθ1
  have hs := (hbound z hz.le hzθ.le).1.of_norm
  unfold tailSeries
  apply hasDerivAt_tsum_of_isPreconnected (u := weight N (j+l+1) θ)
    (t := Ioo (0:ℝ) θ) (y₀ := z) hu isOpen_Ioo isPreconnected_Ioo
    (fun k y _ => term_hasDerivAt N j l k y)
    (fun k y hy => derivativeTerm_bound N j l k y θ hθ hθ1 hy.1.le hy.2.le)
    ⟨hz,hzθ⟩ hs ⟨hz,hzθ⟩

def EulerRight (f : ℝ → ℝ) (z : ℝ) : ℝ := z*deriv f z
def EulerLeft (f : ℝ → ℝ) (z : ℝ) : ℝ := -2*f z-z*deriv f z

theorem tail_euler_right (N j l : ℕ) (z : ℝ) (hz : 0 < z) (hz1 : z < 1) :
    EulerRight (tailSeries N j l) z = tailSeries N j (l+1) z := by
  unfold EulerRight
  rw [(tail_hasDerivAt N j l z hz hz1).deriv]
  unfold tailSeries
  rw [← tsum_mul_left]
  exact tsum_congr (term_euler_right N j l · z)

theorem tail_euler_left (N j l : ℕ) (z : ℝ) (hz : 0 < z) (hz1 : z < 1) :
    EulerLeft (tailSeries N j l) z = tailSeries N (j+1) l z := by
  obtain ⟨C,hC,hbound⟩ := shiftedEulerTail_bound N j l z hz hz1
  obtain ⟨D,hD,hd⟩ := shiftedEulerTail_bound N j (l+1) z hz hz1
  have hs := ((hbound z hz.le le_rfl).1.of_norm).mul_left (-2)
  have ht := (hd z hz.le le_rfl).1.of_norm
  unfold EulerLeft
  rw [show z*deriv (tailSeries N j l) z = tailSeries N j (l+1) z from
    tail_euler_right N j l z hz hz1]
  unfold tailSeries
  rw [← tsum_mul_left,← hs.tsum_sub ht]
  apply tsum_congr
  intro k
  rw [← term_euler_right]
  exact term_euler_left N j l k z

#print axioms term_hasDerivAt
#print axioms derivativeTerm_bound
#print axioms tail_hasDerivAt
#print axioms tail_euler_right
#print axioms tail_euler_left
end HBL.V7.EulerTail
