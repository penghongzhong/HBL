module
public import Mathlib.Analysis.Calculus.FDeriv.Bilinear
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.GCongr

/-! Bilinear composition with real Fréchet derivatives on normed spaces.
All bounds are uniform over balls, including in infinite dimension. -/
@[expose] public section
noncomputable section
namespace HBL.V7.Item41
variable {E F G H : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- Bounded and Lipschitz on each ball about zero. -/
def BallLip (f : E → F) : Prop :=
  ∀ R : ℝ, 0 ≤ R → ∃ C : ℝ, 0 < C ∧
    (∀ x, ‖x‖ ≤ R → ‖f x‖ ≤ C) ∧
    (∀ x y, ‖x‖ ≤ R → ‖y‖ ≤ R → ‖f x - f y‖ ≤ C * ‖x-y‖)

omit [NormedSpace ℝ E] [NormedSpace ℝ F] in
theorem BallLip.const (a : F) : BallLip (fun _ : E => a) := by
  intro R _
  refine ⟨‖a‖+1, by positivity, fun _ _ => le_add_of_nonneg_right zero_le_one, ?_⟩
  intro x y _ _
  rw [sub_self,norm_zero]
  positivity

omit [NormedSpace ℝ E] [NormedSpace ℝ F] in
theorem BallLip.sum {f g : E → F} (hf : BallLip f) (hg : BallLip g) :
    BallLip (fun x => f x + g x) := by
  intro R hR
  obtain ⟨A,hA,hfa,hfb⟩ := hf R hR
  obtain ⟨B,hB,hga,hgb⟩ := hg R hR
  refine ⟨A+B, by positivity,
    fun x hx => (norm_add_le _ _).trans (add_le_add (hfa x hx) (hga x hx)), ?_⟩
  intro x y hx hy
  rw [add_sub_add_comm,add_mul]
  exact (norm_add_le _ _).trans (add_le_add (hfb x y hx hy) (hgb x y hx hy))

omit [NormedSpace ℝ E] in
theorem BallLip.prod {f : E → F} {g : E → G} (B : F →L[ℝ] G →L[ℝ] H)
    (hf : BallLip f) (hg : BallLip g) :
    BallLip (fun x => B (f x) (g x)) := by
  intro R hR
  obtain ⟨a,ha,hfa,hfb⟩ := hf R hR
  obtain ⟨b,hb,hga,hgb⟩ := hg R hR
  have hn (x : F) (y : G) : ‖B x y‖ ≤ ‖B‖ * ‖x‖ * ‖y‖ :=
    ((B x).le_opNorm y).trans (mul_le_mul_of_nonneg_right (B.le_opNorm x) (norm_nonneg _))
  refine ⟨2*(‖B‖+1)*a*b, by positivity, ?_, ?_⟩
  · intro x hx
    apply (hn _ _).trans
    have h : ‖B‖ ≤ 2*(‖B‖+1) := by linarith [norm_nonneg B]
    gcongr
    · exact hfa x hx
    · exact hga x hx
  intro x y hx hy
  have he : B (f x) (g x) - B (f y) (g y) =
      B (f x - f y) (g x) + B (f y) (g x - g y) := by
    rw [map_sub, sub_apply, map_sub, sub_add_sub_cancel]
  rw [he]
  calc
    _ ≤ ‖B‖ * ‖f x - f y‖ * ‖g x‖ + ‖B‖ * ‖f y‖ * ‖g x - g y‖ :=
      (norm_add_le _ _).trans (add_le_add (hn _ _) (hn _ _))
    _ ≤ (‖B‖+1) * (a*‖x-y‖) * b + (‖B‖+1) * a * (b*‖x-y‖) := by
      have hc : ‖B‖ ≤ ‖B‖ + 1 := le_add_of_nonneg_right zero_le_one
      gcongr
      · exact hfb x y hx hy
      · exact hga x hx
      · exact hfa y hy
      · exact hgb x y hx hy
    _ = _ := by ring

structure Controlled (f : E → F) : Prop where
  diff : Differentiable ℝ f
  val : BallLip f
  slope : BallLip (fderiv ℝ f)

theorem controlled_id : Controlled (fun x : E => x) := by
  refine ⟨differentiable_id, ?_, ?_⟩
  · intro R hR
    refine ⟨R+1, by positivity, fun x hx => by linarith, ?_⟩
    intro x y _ _
    exact le_mul_of_one_le_left (norm_nonneg _) (by linarith)
  · have h : fderiv ℝ (fun x : E => x) = fun _ => ContinuousLinearMap.id ℝ E :=
      funext fun x => (hasFDerivAt_id x).fderiv
    rw [h]
    exact BallLip.const _

theorem Controlled.prod {f : E → F} {g : E → G} (B : F →L[ℝ] G →L[ℝ] H)
    (hf : Controlled f) (hg : Controlled g) : Controlled (fun x => B (f x) (g x)) := by
  refine ⟨fun x => (B.hasFDerivAt_of_bilinear (hf.diff x).hasFDerivAt
    (hg.diff x).hasFDerivAt).differentiableAt, BallLip.prod B hf.val hg.val, ?_⟩
  have h : fderiv ℝ (fun x => B (f x) (g x)) =
      fun x => B.precompR E (f x) (fderiv ℝ g x) + B.precompL E (fderiv ℝ f x) (g x) :=
    funext fun x => B.fderiv_of_bilinear (hf.diff x) (hg.diff x)
  rw [h]
  exact (BallLip.prod (B.precompR E) hf.val hg.slope).sum
    (BallLip.prod (B.precompL E) hf.slope hg.val)

theorem Controlled.post {f : E → F} (hf : Controlled f) (A : F →L[ℝ] G) :
    Controlled (fun x => A (f x)) := by
  have hd (x : E) : HasFDerivAt (fun y => A (f y)) (A.comp (fderiv ℝ f x)) x :=
    A.hasFDerivAt.comp x (hf.diff x).hasFDerivAt
  refine ⟨fun x => (hd x).differentiableAt, ?_, ?_⟩
  · exact BallLip.prod (ContinuousLinearMap.apply ℝ G) hf.val (BallLip.const A)
  · have h : fderiv ℝ (fun x => A (f x)) = fun x => A.comp (fderiv ℝ f x) :=
      funext fun x => (hd x).fderiv
    rw [h]
    exact BallLip.prod (ContinuousLinearMap.compL ℝ E F G) (BallLip.const A) hf.slope

def remainder (f : E → F) (v q : E) := f (v+q) - f v - fderiv ℝ f v q

/-- A single derivative Lipschitz estimate on a ball of radius M+1
gives both bounds with the same positive constant. -/
theorem Controlled.remainder_bounds {f : E → F} (hf : Controlled f)
    (M : ℝ) (hM : 0 ≤ M) :
    ∃ C : ℝ, 0 < C ∧ ∀ v q p : E, ‖v‖ ≤ M → ‖q‖ + ‖p‖ ≤ 1 →
      ‖remainder f v q‖ ≤ C*‖q‖^2 ∧
      ‖remainder f v q - remainder f v p‖ ≤ C*(‖q‖+‖p‖)*‖q-p‖ := by
  obtain ⟨C,hC,_,hL⟩ := hf.slope (M+1) (by positivity)
  have main (v q p : E) (hv : ‖v‖ ≤ M) (hp : ‖q‖+‖p‖ ≤ 1) :
      ‖remainder f v q - remainder f v p‖ ≤ C*(‖q‖+‖p‖)*‖q-p‖ := by
    let B := Metric.closedBall v (‖q‖+‖p‖)
    have hB (x : E) (hx : x ∈ B) : ‖fderiv ℝ f x - fderiv ℝ f v‖ ≤ C*(‖q‖+‖p‖) := by
      have hxv : ‖x-v‖ ≤ ‖q‖+‖p‖ := by simpa [B,Metric.mem_closedBall,dist_eq_norm] using hx
      have hX : ‖x‖ ≤ M+1 := by linarith [norm_le_norm_sub_add x v]
      exact (hL x v hX (by linarith)).trans (mul_le_mul_of_nonneg_left hxv hC.le)
    have hpB : v+p ∈ B := by
      simp [B,Metric.mem_closedBall,dist_eq_norm]
    have hqB : v+q ∈ B := by
      simp [B,Metric.mem_closedBall,dist_eq_norm]
    have h := (convex_closedBall v (‖q‖+‖p‖)).norm_image_sub_le_of_norm_hasFDerivWithin_le'
      (fun x _ => (hf.diff x).hasFDerivAt.hasFDerivWithinAt) hB hpB hqB
    rw [add_sub_add_left_eq_sub,map_sub] at h
    unfold remainder
    rw [sub_sub_sub_comm,sub_sub_sub_cancel_right]
    exact h
  refine ⟨C,hC,fun v q p hv hp => ⟨?_, main v q p hv hp⟩⟩
  have h0 := main v q 0 hv (by rw [norm_zero]; linarith [norm_nonneg p])
  simpa [remainder,pow_two,mul_assoc] using h0

#print axioms Controlled.prod
#print axioms Controlled.post
#print axioms Controlled.remainder_bounds
end HBL.V7.Item41
