import HBL.V7.MultipoleRatioRemainder
import HBL.V7.ExplicitAngularKernel
import Mathlib.Tactic

/-!
Two-radius Euler differentiation of the actual angular-kernel remainder.
The chain rule is performed in each actual radius, and local equality
on the strictly separated positive-radius region transports derivatives.
-/
noncomputable section
open Set Filter Topology
namespace HBL.V7.TwoRadius
open HBL.V7.Multipole HBL.V7.EulerTail HBL.V7.Spherical
open HBL.Modulation.AffineTail

def leftEuler (f : ℝ → ℝ → ℝ) (M m : ℝ) : ℝ :=
  M * deriv (fun x => f x m) M

def rightEuler (f : ℝ → ℝ → ℝ) (M m : ℝ) : ℝ :=
  m * deriv (fun x => f M x) m

def iterL : ℕ → (ℝ → ℝ → ℝ) → (ℝ → ℝ → ℝ)
  | 0, f => f
  | j+1, f => leftEuler (iterL j f)

def iterR : ℕ → (ℝ → ℝ → ℝ) → (ℝ → ℝ → ℝ)
  | 0, f => f
  | l+1, f => rightEuler (iterR l f)

def agree (f g : ℝ → ℝ → ℝ) : Prop :=
  ∀ M m : ℝ, 0 < m → m < M → f M m = g M m

theorem leftEuler_congr {f g : ℝ → ℝ → ℝ} (h : agree f g) :
    agree (leftEuler f) (leftEuler g) := by
  intro M m hm hlt
  have he : (fun x : ℝ => f x m) =ᶠ[nhds M] (fun x => g x m) := by
    filter_upwards [isOpen_Ioi.mem_nhds hlt] with x hx
    exact h x m hm hx
  unfold leftEuler
  rw [he.deriv_eq]

theorem rightEuler_congr {f g : ℝ → ℝ → ℝ} (h : agree f g) :
    agree (rightEuler f) (rightEuler g) := by
  intro M m hm hlt
  have he : (fun x : ℝ => f M x) =ᶠ[nhds m] (fun x => g M x) := by
    filter_upwards [isOpen_Ioo.mem_nhds (show m ∈ Ioo (0:ℝ) M from ⟨hm,hlt⟩)]
      with x hx
    exact h M x hx.1 hx.2
  unfold rightEuler
  rw [he.deriv_eq]

def lift (F : ℝ → ℝ) (M m : ℝ) : ℝ :=
  (4*Real.pi)*(M⁻¹)^2*F (m/M)

theorem leftEuler_lift (F : ℝ → ℝ) (M m : ℝ) (hM : M ≠ 0)
    (hF : DifferentiableAt ℝ F (m/M)) :
    leftEuler (lift F) M m = lift (EulerLeft F) M m := by
  have ha := ((hasDerivAt_id M).inv hM).pow 2
  have hb := (hasDerivAt_const M m).div (hasDerivAt_id M) hM
  have hb' : HasDerivAt (fun x : ℝ => m/x) (-m/M^2) M := by
    convert hb using 1
    all_goals first | rfl | simp [id_eq]
  have hc := hF.hasDerivAt.comp M hb'
  have hd := (ha.const_mul (4*Real.pi)).mul hc
  have hd' : HasDerivAt (fun x => lift F x m)
      ((4*Real.pi)*(-2/M^3)*F (m/M) +
        (4*Real.pi)*(M⁻¹)^2*(deriv F (m/M)*(-m/M^2))) M := by
    convert hd using 1
    · rfl
    · change (4*Real.pi)*(-2/M^3)*F (m/M) +
          (4*Real.pi)*(M⁻¹)^2*(deriv F (m/M)*(-m/M^2)) =
          (4*Real.pi)*((2:ℝ)*M⁻¹^(2-1)*(-1/M^2))*F (m/M) +
          (4*Real.pi)*(M⁻¹)^2*(deriv F (m/M)*(-m/M^2))
      norm_num
      field_simp [hM]
      ring
      simp
  unfold leftEuler
  rw [hd'.deriv]
  unfold lift EulerLeft
  field_simp [hM]
  ring

theorem rightEuler_lift (F : ℝ → ℝ) (M m : ℝ) (_hM : M ≠ 0)
    (hF : DifferentiableAt ℝ F (m/M)) :
    rightEuler (lift F) M m = lift (EulerRight F) M m := by
  have ha := (hasDerivAt_id m).div_const M
  have ha' : HasDerivAt (fun x : ℝ => x/M) (1/M) m := ha
  have hb := hF.hasDerivAt.comp m ha'
  have hc := hb.const_mul ((4*Real.pi)*(M⁻¹)^2)
  have hc' : HasDerivAt (fun x => lift F M x)
      ((4*Real.pi)*(M⁻¹)^2*(deriv F (m/M)*(1/M))) m := hc
  unfold rightEuler
  rw [hc'.deriv]
  unfold lift EulerRight
  ring

def angularRemainder (N : ℕ) (M m : ℝ) : ℝ :=
  angularIntegral axis M m - (4*Real.pi)*(M⁻¹)^2*partialSum N (m/M)

theorem angularRemainder_eq_lift (N : ℕ) :
    agree (angularRemainder N) (lift (tailSeries N 0 0)) := by
  intro M m hm hlt
  have hM : 0 < M := hm.trans hlt
  have hz : 0 < m/M := div_pos hm hM
  have hz1 : m/M < 1 := (div_lt_one hM).2 hlt
  have h := shifted_tail_identity N (m/M) hz hz1
  rw [actualRemainder,normalizedRow,ite_eq_right hz.ne'] at h
  have hk : angularIntegral axis M m =
      (2*Real.pi/(M*m))*hartreeRadialLog M m :=
    explicit_angular_kernel M m hM hm hlt.ne'
  rw [radial_log_ratio M m hM hm hlt] at hk
  unfold angularRemainder lift
  rw [hk,← h]
  field_simp [hM.ne',hm.ne']
  ring

theorem leftEuler_tail (N j l : ℕ) :
    agree (leftEuler (lift (tailSeries N j l))) (lift (tailSeries N (j+1) l)) := by
  intro M m hm hlt
  have hM : 0 < M := hm.trans hlt
  have hz : 0 < m/M := div_pos hm hM
  have hz1 : m/M < 1 := (div_lt_one hM).2 hlt
  rw [leftEuler_lift _ _ _ hM.ne'
    (tail_hasDerivAt N j l (m/M) hz hz1).differentiableAt,
    lift,lift,tail_euler_left N j l (m/M) hz hz1]

theorem rightEuler_tail (N j l : ℕ) :
    agree (rightEuler (lift (tailSeries N j l))) (lift (tailSeries N j (l+1))) := by
  intro M m hm hlt
  have hM : 0 < M := hm.trans hlt
  have hz : 0 < m/M := div_pos hm hM
  have hz1 : m/M < 1 := (div_lt_one hM).2 hlt
  rw [rightEuler_lift _ _ _ hM.ne'
    (tail_hasDerivAt N j l (m/M) hz hz1).differentiableAt,
    lift,lift,tail_euler_right N j l (m/M) hz hz1]

theorem angular_iterR (N l : ℕ) :
    agree (iterR l (angularRemainder N)) (lift (tailSeries N 0 l)) := by
  induction l with
  | zero => exact angularRemainder_eq_lift N
  | succ l ih =>
    intro M m hm hlt
    change rightEuler (iterR l (angularRemainder N)) M m = _
    exact (rightEuler_congr ih M m hm hlt).trans (rightEuler_tail N 0 l M m hm hlt)

theorem angular_iterEuler (N j l : ℕ) :
    agree (iterL j (iterR l (angularRemainder N))) (lift (tailSeries N j l)) := by
  induction j with
  | zero => exact angular_iterR N l
  | succ j ih =>
    intro M m hm hlt
    change leftEuler (iterL j (iterR l (angularRemainder N))) M m = _
    exact (leftEuler_congr ih M m hm hlt).trans (leftEuler_tail N j l M m hm hlt)

theorem angular_Euler_remainder_bound (N j l : ℕ) (θ : ℝ)
    (hθ : 0 < θ) (hθ1 : θ < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ M m : ℝ, 0 < m → m < M → m/M ≤ θ →
      |iterL j (iterR l (angularRemainder N)) M m| ≤
        C*(M⁻¹)^2*(m/M)^(2*N+2) := by
  obtain ⟨C,hC,h⟩ := shiftedEulerTail_bound N j l θ hθ hθ1
  refine ⟨4*Real.pi*C,by positivity,?_⟩
  intro M m hm hlt hzθ
  have hM : 0 < M := hm.trans hlt
  have hz : 0 < m/M := div_pos hm hM
  rw [angular_iterEuler N j l M m hm hlt,lift,abs_mul,
    abs_of_nonneg (by positivity : 0 ≤ 4*Real.pi*(M⁻¹)^2)]
  calc
    _ ≤ (4*Real.pi)*(M⁻¹)^2*(C*(m/M)^(2*N+2)) :=
      mul_le_mul_of_nonneg_left (h (m/M) hz.le hzθ).2 (by positivity)
    _ = _ := by ring

#print axioms leftEuler_lift
#print axioms rightEuler_lift
#print axioms angularRemainder_eq_lift
#print axioms angular_iterEuler
#print axioms angular_Euler_remainder_bound
end HBL.V7.TwoRadius
