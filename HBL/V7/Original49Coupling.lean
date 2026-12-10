module
public import HBL.V7.Original49Diagonal
public import HBL.V7.Original50FixedPoint

/-! Spatial realization and time regularity of the uncoupled flow remain
explicit. No inverse, norm, or solvability of the coupled system is assumed. -/
@[expose] public section
noncomputable section
open MeasureTheory Set
namespace HBL.V7.Item49

structure Model (X E : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] (S m μ e C b : ℝ)
    extends Split E S m μ e C where
  ev : ℝ → X →L[ℝ] E
  upper : ∀ s ≥ S, ∀ x, s^m * ‖ev s x‖ ≤ ‖x‖
  lower : ∀ x, ∀ K : ℝ, 0 ≤ K → (∀ s ≥ S, s^m * ‖ev s x‖ ≤ K) → ‖x‖ ≤ K
  admissible : (ℝ → E) → Prop
  finite : ∀ f, admissible f → ∃ a : ℝ, 0 ≤ a ∧ Bound S m f a
  meas : ∀ f, admissible f → toSplit.Meas f
  L₀ : X → ℝ → E
  realize : ∀ f, admissible f →
    (∀ s ≥ S, IntegrableOn (fun t => U s t (f t)) (Ioi s) ∧
      IntegrableOn (fun t => V s t (f t)) (Ioc S s)) →
    (∃ a : ℝ, 0 ≤ a ∧ ∀ s ≥ S, s^m * ‖toSplit.D f s‖ ≤ a) →
    ∃ x, ∀ s ≥ S, ev s x = toSplit.D f s ∧ L₀ x s = f s
  P : ℝ → E →L[ℝ] E
  hb : 0 ≤ b
  coeff : ∀ s ≥ S, ∀ x, s*‖P s x‖ ≤ b*‖x‖
  closed : ∀ f, admissible f → ∀ x, admissible (fun s => f s + P s (ev s x))
  gap : 4*C*b ≤ m-μ

namespace Model
variable {X E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup E] [NormedSpace ℝ E] {S m μ e C b B : ℝ}
  (A : Model X E S m μ e C b) {f g : ℝ → E}

include A in
theorem gain_nonneg : 0 ≤ gain m μ C :=
  div_nonneg (mul_nonneg (by norm_num) A.hc) (sub_pos.mpr A.hm).le

include A in
theorem small : gain m μ C*b ≤ 1/2 := by
  unfold gain
  rw [div_mul_eq_mul_div, div_le_iff₀ (sub_pos.mpr A.hm)]
  linarith [A.gap]

def rhs (f : ℝ → E) (x : X) := fun s => f s + A.P s (A.ev s x)

theorem lift_diag (hf : A.admissible f) :
    ∃ x, ∀ s ≥ S, A.ev s x = A.toSplit.D f s ∧ A.L₀ x s = f s := by
  obtain ⟨a,ha,h⟩ := A.finite f hf
  have hr {s : ℝ} (hs : S ≤ s) := A.toSplit.diagonal (A.meas f hf) ha h hs
  exact A.realize f hf (fun _ hs => ⟨(hr hs).1,(hr hs).2.1⟩)
    ⟨_,mul_nonneg A.gain_nonneg ha,fun _ hs => (hr hs).2.2⟩

def step (f : ℝ → E) (hf : A.admissible f) (x : X) : X :=
  Classical.choose (A.lift_diag (A.closed f hf x))

theorem step_spec (hf : A.admissible f) (x : X) (s : ℝ) (hs : S ≤ s) :
    A.ev s (A.step f hf x) = A.toSplit.D (A.rhs f x) s ∧
    A.L₀ (A.step f hf x) s = A.rhs f x s :=
  Classical.choose_spec (A.lift_diag (A.closed f hf x)) s hs

theorem coupling (x : X) {s : ℝ} (hs : S ≤ s) :
    s^(m+1)*‖A.P s (A.ev s x)‖ ≤ b*‖x‖ := by
  have h := A.hS.trans_le hs
  rw [Real.rpow_add h,Real.rpow_one,mul_assoc]
  exact (mul_le_mul_of_nonneg_left (A.coeff s hs (A.ev s x))
    (Real.rpow_pos_of_pos h m).le).trans (by
      rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left (A.upper s hs x) A.hb)

theorem step_diff (hf : A.admissible f) (hg : A.admissible g)
    (hb : 0 ≤ B) (h : Bound S m (f-g) B) (x y : X) :
    ‖A.step f hf x - A.step g hg y‖ ≤ gain m μ C * B + 1/2*‖x-y‖ := by
  have hg0 := A.gain_nonneg
  have hb0 := A.hb
  have hb' : 0 ≤ B+b*‖x-y‖ := by positivity
  have hh : Bound S m (A.rhs f x - A.rhs g y) (B+b*‖x-y‖) := by
    intro s hs
    have heq : (A.rhs f x - A.rhs g y) s = (f-g) s + A.P s (A.ev s (x-y)) := by
      simp only [Pi.sub_apply,rhs,map_sub]
      exact add_sub_add_comm _ _ _ _
    rw [heq]
    apply (mul_le_mul_of_nonneg_left (norm_add_le _ _)
      (Real.rpow_pos_of_pos (A.hS.trans_le hs) (m+1)).le).trans
    rw [mul_add]
    exact add_le_add (h s hs) (A.coupling (x-y) hs)
  have hx : A.admissible (A.rhs f x) := A.closed f hf x
  have hy : A.admissible (A.rhs g y) := A.closed g hg y
  apply A.lower _ _ (by positivity)
  intro s hs
  rw [map_sub,(A.step_spec hf x s hs).1,(A.step_spec hg y s hs).1]
  apply (A.toSplit.diag_sub (A.meas _ hx) (A.meas _ hy)
    (A.finite _ hx) (A.finite _ hy) hb' hh hs).trans
  rw [mul_add,← mul_assoc]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right A.small (norm_nonneg _))

theorem contracts (hf : A.admissible f) :
    ContractingWith (⟨1/2,by norm_num⟩ : NNReal) (A.step f hf) := by
  refine ⟨show (1:ℝ)/2 < 1 by norm_num,LipschitzWith.of_dist_le_mul ?_⟩
  intro x y
  rw [dist_eq_norm_sub,dist_eq_norm_sub]
  change ‖A.step f hf x - A.step f hf y‖ ≤ (1:ℝ)/2 * ‖x-y‖
  simpa only [mul_zero,zero_add] using A.step_diff hf hf le_rfl
    (show Bound S m (f-f) 0 from fun _ _ => by simp) x y

#print axioms gain_nonneg
#print axioms small
#print axioms lift_diag
#print axioms step_spec
#print axioms coupling
#print axioms step_diff
#print axioms contracts
end Model
end HBL.V7.Item49
