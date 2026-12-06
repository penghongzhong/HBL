import HBL.V7.MultipoleFullUniform
import Mathlib.Tactic

/-!
Identify the sum of the full differentiated angular modes with the
actual iterated Euler derivative. Work on the signed open ratio region
so the identity remains valid at the smaller radius zero.
-/
noncomputable section
open Set Filter Topology
namespace HBL.V7.TwoRadius
open HBL.V7.Multipole HBL.V7.EulerTail HBL.V7.Spherical

theorem tail_summable_abs (N j l : ℕ) (z : ℝ) (hz : |z| < 1) :
    Summable (fun k => term N j l z k) := by
  let θ := (1+|z|)/2
  have hθ : 0 < θ := by dsimp [θ]; linarith [abs_nonneg z]
  have hθ1 : θ < 1 := by dsimp [θ]; linarith
  have hzθ : |z| ≤ θ := by dsimp [θ]; linarith
  obtain ⟨C,hC,h⟩ := shiftedEulerTail_bound N j l θ hθ hθ1
  have hs := (h |z| (abs_nonneg z) hzθ).1
  apply Summable.of_norm
  exact hs.congr (fun k => (term_norm_abs N j l k z).symm)

theorem tail_right_abs (N j l : ℕ) (z : ℝ) (hz : |z| < 1) :
    EulerRight (tailSeries N j l) z = tailSeries N j (l+1) z := by
  unfold EulerRight
  rw [(tailSeries_hasDerivAt_abs N j l z hz).deriv]
  unfold tailSeries
  rw [← tsum_mul_left]
  exact tsum_congr (term_euler_right N j l · z)

theorem tail_left_abs (N j l : ℕ) (z : ℝ) (hz : |z| < 1) :
    EulerLeft (tailSeries N j l) z = tailSeries N (j+1) l z := by
  have hs := (tail_summable_abs N j l z hz).mul_left (-2)
  have ht := tail_summable_abs N j (l+1) z hz
  unfold EulerLeft
  rw [show z*deriv (tailSeries N j l) z = tailSeries N j (l+1) z from
    tail_right_abs N j l z hz]
  unfold tailSeries
  rw [← tsum_mul_left,← hs.tsum_sub ht]
  apply tsum_congr
  intro k
  rw [← term_euler_right]
  exact term_euler_left N j l k z

def fullProfile (j l : ℕ) (z : ℝ) : ℝ :=
  (-(2:ℝ))^j*(0:ℝ)^l + tailSeries 0 j l z

theorem fullProfile_hasDerivAt (j l : ℕ) (z : ℝ) (hz : |z| < 1) :
    HasDerivAt (fullProfile j l) (∑' k,derivativeTerm 0 j l k z) z := by
  have h := (hasDerivAt_const z ((-(2:ℝ))^j*(0:ℝ)^l)).add
    (tailSeries_hasDerivAt_abs 0 j l z hz)
  change HasDerivAt (fullProfile j l) (0 + ∑' k,derivativeTerm 0 j l k z) z at h
  rwa [zero_add] at h

theorem fullProfile_right (j l : ℕ) (z : ℝ) (hz : |z| < 1) :
    EulerRight (fullProfile j l) z = fullProfile j (l+1) z := by
  have h := tail_right_abs 0 j l z hz
  unfold EulerRight at h ⊢
  rw [(fullProfile_hasDerivAt j l z hz).deriv,
    (tailSeries_hasDerivAt_abs 0 j l z hz).deriv] at *
  unfold fullProfile
  rw [pow_succ (0:ℝ) l,mul_zero, mul_zero,zero_add]
  exact h

theorem fullProfile_left (j l : ℕ) (z : ℝ) (hz : |z| < 1) :
    EulerLeft (fullProfile j l) z = fullProfile (j+1) l z := by
  have h := tail_left_abs 0 j l z hz
  unfold EulerLeft at h ⊢
  rw [(fullProfile_hasDerivAt j l z hz).deriv,
    (tailSeries_hasDerivAt_abs 0 j l z hz).deriv] at *
  unfold fullProfile
  rw [pow_succ (-(2:ℝ)) j]
  linarith

theorem fullProfile_hasSum (j l : ℕ) (z : ℝ) (hz : |z| < 1) :
    HasSum (fun n => mode j l n z) (fullProfile j l z) := by
  have hs : Summable (fun n => mode j l n z) := by
    apply (summable_nat_add_iff 1).1
    simp_rw [mode_succ]
    exact tail_summable_abs 0 j l z hz
  have h := hs.sum_add_tsum_nat_add 1
  have ht : (∑' k : ℕ, mode j l (k+1) z) = tailSeries 0 j l z := by
    unfold tailSeries
    apply tsum_congr
    intro k
    rw [mode_succ]
  rw [Finset.sum_range_one,mode_zero,ht] at h
  change fullProfile j l z = ∑' n, mode j l n z at h
  rw [h]
  exact hs.hasSum

def agreeSigned (f g : ℝ → ℝ → ℝ) : Prop :=
  ∀ M m : ℝ, |m| < M → f M m = g M m

theorem signed_left_congr {f g : ℝ → ℝ → ℝ} (h : agreeSigned f g) :
    agreeSigned (leftEuler f) (leftEuler g) := by
  intro M m hm
  have he : (fun x : ℝ => f x m) =ᶠ[nhds M] (fun x => g x m) := by
    filter_upwards [isOpen_Ioi.mem_nhds hm] with x hx
    exact h x m hx
  unfold leftEuler
  rw [he.deriv_eq]

theorem signed_right_congr {f g : ℝ → ℝ → ℝ} (h : agreeSigned f g) :
    agreeSigned (rightEuler f) (rightEuler g) := by
  intro M m hm
  have he : (fun x : ℝ => f M x) =ᶠ[nhds m] (fun x => g M x) := by
    filter_upwards [isOpen_Ioo.mem_nhds (abs_lt.mp hm)] with x hx
    exact h M x (abs_lt.mpr hx)
  unfold rightEuler
  rw [he.deriv_eq]

theorem signed_ratio (M m : ℝ) (hm : |m| < M) : |m/M| < 1 := by
  have hM : 0 < M := (abs_nonneg m).trans_lt hm
  rw [abs_div,abs_of_pos hM,div_lt_one hM]
  exact hm

theorem signed_full_base :
    agreeSigned (angularIntegral axis) (lift (fullProfile 0 0)) := by
  intro M m hm
  have hM : 0 < M := (abs_nonneg m).trans_lt hm
  have h := angularRemainder_signed 0 M m hM hm
  have hp : partialSum 0 (m/M) = 1 := by simp [partialSum,coeff]
  unfold angularRemainder lift at h
  rw [hp,mul_one] at h
  unfold lift fullProfile
  simp only [pow_zero,one_mul]
  calc
    _ = (4*Real.pi)*(M⁻¹)^2 + (4*Real.pi)*(M⁻¹)^2*tailSeries 0 0 0 (m/M) := by linarith only [h]
    _ = _ := by ring

theorem signed_full_right (j l : ℕ) :
    agreeSigned (rightEuler (lift (fullProfile j l))) (lift (fullProfile j (l+1))) := by
  intro M m hm
  have hM : 0 < M := (abs_nonneg m).trans_lt hm
  have hz := signed_ratio M m hm
  rw [rightEuler_lift _ _ _ hM.ne' (fullProfile_hasDerivAt j l _ hz).differentiableAt]
  unfold lift
  rw [fullProfile_right j l _ hz]

theorem signed_full_left (j l : ℕ) :
    agreeSigned (leftEuler (lift (fullProfile j l))) (lift (fullProfile (j+1) l)) := by
  intro M m hm
  have hM : 0 < M := (abs_nonneg m).trans_lt hm
  have hz := signed_ratio M m hm
  rw [leftEuler_lift _ _ _ hM.ne' (fullProfile_hasDerivAt j l _ hz).differentiableAt]
  unfold lift
  rw [fullProfile_left j l _ hz]

theorem signed_full_iterR (l : ℕ) :
    agreeSigned (iterR l (angularIntegral axis)) (lift (fullProfile 0 l)) := by
  induction l with
  | zero => exact signed_full_base
  | succ l ih =>
    intro M m hm
    change rightEuler (iterR l (angularIntegral axis)) M m = _
    exact (signed_right_congr ih M m hm).trans (signed_full_right 0 l M m hm)

theorem signed_full_iterEuler (j l : ℕ) :
    agreeSigned (iterL j (iterR l (angularIntegral axis))) (lift (fullProfile j l)) := by
  induction j with
  | zero => exact signed_full_iterR l
  | succ j ih =>
    intro M m hm
    change leftEuler (iterL j (iterR l (angularIntegral axis))) M m = _
    exact (signed_left_congr ih M m hm).trans (signed_full_left j l M m hm)

theorem full_mode_hasSum_actual (j l : ℕ) (M m : ℝ) (hm : |m| < M) :
    HasSum (fun n => lift (mode j l n) M m)
      (iterL j (iterR l (angularIntegral axis)) M m) := by
  rw [signed_full_iterEuler j l M m hm]
  exact (fullProfile_hasSum j l (m/M) (signed_ratio M m hm)).mul_left
    ((4*Real.pi)*(M⁻¹)^2)

theorem full_mode_uniform_actual (j l : ℕ) (δ θ : ℝ)
    (hδ : 0 < δ) (hθ : 0 < θ) (hθ1 : θ < 1) :
    TendstoUniformlyOn
      (fun s : Finset ℕ => fun x : ℝ × ℝ => ∑ n ∈ s,lift (mode j l n) x.1 x.2)
      (fun x : ℝ × ℝ => iterL j (iterR l (angularIntegral axis)) x.1 x.2)
      atTop {x | δ ≤ x.1 ∧ |x.2/x.1| ≤ θ} := by
  apply (full_mode_uniform j l δ θ hδ hθ hθ1).congr_right
  intro x hx
  have hM := hδ.trans_le hx.1
  have hratio := hx.2.trans_lt hθ1
  rw [abs_div,abs_of_pos hM,div_lt_one hM] at hratio
  exact (full_mode_hasSum_actual j l x.1 x.2 hratio).tsum_eq

#print axioms fullProfile_hasSum
#print axioms signed_full_iterEuler
#print axioms full_mode_hasSum_actual
#print axioms full_mode_uniform_actual
end HBL.V7.TwoRadius
