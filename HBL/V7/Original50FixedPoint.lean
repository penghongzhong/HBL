module
public import HBL.V7.Original41Weight
public import Mathlib.Topology.MetricSpace.Contracting
public import Mathlib.Tactic.NormNum

/-! The regularity of the admissible source class and the normalized Green
operator are separate analytic inputs. The nonlinear Lipschitz constant
and the fixed point are proved here, with the sign dictated by F(V+q). -/
@[expose] public section
noncomputable section
open Set
namespace HBL.V7.Item50

theorem ball_contraction {X : Type*} [NormedAddCommGroup X] [CompleteSpace X]
    (T : X → X) {r : ℝ} (hr : 0 ≤ r) (hzero : ‖T 0‖ ≤ r/2)
    (hl : ∀ x y, ‖x‖ ≤ r → ‖y‖ ≤ r → ‖T x - T y‖ ≤ 1/2 * ‖x-y‖) :
    ∃! x, ‖x‖ ≤ r ∧ T x = x := by
  let U := {x : X | ‖x‖ ≤ r}
  have hu : IsClosed U := isClosed_le continuous_norm continuous_const
  let : CompleteSpace U := hu.isComplete.completeSpace_coe
  let : Nonempty U := ⟨⟨0,by simpa [U] using hr⟩⟩
  have ht (x : U) : T x ∈ U := by
    have hx : ‖(x : X)‖ ≤ r := x.property
    have h := hl x 0 hx (by simpa using hr)
    rw [sub_zero] at h
    change ‖T x‖ ≤ r
    linarith [norm_le_norm_sub_add (T x) (T 0)]
  let F : U → U := fun x => ⟨T x,ht x⟩
  let c : NNReal := ⟨1/2,by norm_num⟩
  have hF : ContractingWith c F := by
    refine ⟨show (1:ℝ)/2 < 1 by norm_num,LipschitzWith.of_dist_le_mul ?_⟩
    intro x y
    change dist (T x) (T y) ≤ 1/2 * dist (x:X) y
    rw [dist_eq_norm,dist_eq_norm]
    exact hl x y x.property y.property
  let u := ContractingWith.fixedPoint F hF
  refine ⟨u,⟨u.property,congrArg Subtype.val hF.fixedPoint_isFixedPt⟩,?_⟩
  intro y hy
  have hh : Function.IsFixedPt F (⟨y,hy.1⟩ : U) := Subtype.ext hy.2
  exact congrArg Subtype.val (hF.fixedPoint_unique hh)

variable {X E D F P : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup P] [NormedSpace ℝ P]

def source (A : Item41.Factors E D F P) (ev : ℝ → X →L[ℝ] E)
    (R V : ℝ → E) (x : X) (s : ℝ) := -R s - A.Q (V s) (ev s x)

/-- Path evaluation is controlled by the weighted norm. The inverse
only needs to act on the indicated admissible class. -/
structure Green (X E : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] (S m K : ℝ) where
  ev : ℝ → X →L[ℝ] E
  bound : ∀ s ≥ S, ∀ x, s^m * ‖ev s x‖ ≤ ‖x‖
  admissible : (ℝ → E) → Prop
  G : (ℝ → E) → X
  L : X → ℝ → E
  right : ∀ f, admissible f → ∀ s ≥ S, L (G f) s = f s
  estimate : ∀ f, admissible f → ∀ B : ℝ, 0 ≤ B →
    (∀ s ≥ S, s^(m+1)*‖f s‖ ≤ B) → ‖G f‖ ≤ K*B
  difference : ∀ f g, admissible f → admissible g → ∀ B : ℝ, 0 ≤ B →
    (∀ s ≥ S, s^(m+1)*‖f s - g s‖ ≤ B) → ‖G f - G g‖ ≤ K*B

theorem weighted_fixed_point [CompleteSpace X] (A : Item41.Factors E D F P)
    {M S m K : ℝ} (hM : 0 ≤ M) (hs : 0 < S) (hm : 1 ≤ m) (_hk : 0 ≤ K)
    (H : Green X E S m K) (V : ℝ → E) (hv : ∀ s ≥ S, ‖V s‖ ≤ M) :
    ∃ C : ℝ, 0 < C ∧ ∀ (R : ℝ → E) (B r : ℝ), 0 ≤ B → 0 ≤ r →
      (∀ s ≥ S, s^(m+1)*‖R s‖ ≤ B) → K*B ≤ r/2 → 2*r ≤ S^m →
      K*(C*S^(1-m)*(r+r)) ≤ 1/2 →
      (∀ x, ‖x‖ ≤ r → H.admissible (source A H.ev R V x)) →
      ∃! x, ‖x‖ ≤ r ∧ H.G (source A H.ev R V x) = x ∧
        ∀ s ≥ S, R s + H.L x s + A.Q (V s) (H.ev s x) = 0 := by
  obtain ⟨C,hc,hq⟩ := A.weighted_remainder M hM
  refine ⟨C,hc,?_⟩
  intro R B r hb hr hR hr0 hr1 hsml had
  let T (x : X) := H.G (source A H.ev R V x)
  have hz : ‖T 0‖ ≤ r/2 := by
    apply le_trans _ hr0
    apply H.estimate _ (had 0 (by simpa using hr)) B hb
    intro s h
    have h0 : A.Q (V s) 0 = 0 := by
      rw [A.Q_eq]
      simp [Item41.remainder]
    simpa [source,h0] using hR s h
  have hl (x y : X) (hx : ‖x‖ ≤ r) (hy : ‖y‖ ≤ r) :
      ‖T x - T y‖ ≤ 1/2 * ‖x-y‖ := by
    apply le_trans _ (mul_le_mul_of_nonneg_right hsml (norm_nonneg (x-y)))
    rw [mul_assoc K]
    apply H.difference _ _ (had _ hx) (had _ hy) _ (by positivity)
    intro s h
    have hxy := H.bound s h (x-y)
    rw [map_sub] at hxy
    have hb' := (hq hs h hm (show r+r ≤ S^m by linarith)
      _ _ _ (hv s h) ((H.bound s h x).trans hx) ((H.bound s h y).trans hy) hxy).2
    unfold source
    rw [sub_sub_sub_cancel_left,norm_sub_rev]
    exact hb'
  obtain ⟨x,⟨hx,he⟩,hu⟩ := ball_contraction T hr hz hl
  refine ⟨x,⟨hx,he,?_⟩,fun y hy => hu y ⟨hy.1,hy.2.1⟩⟩
  intro s h
  have ht := H.right _ (had _ hx) s h
  change H.L (T x) s = _ at ht
  rw [he] at ht
  rw [ht,source,← add_sub_assoc,add_neg_cancel,zero_sub,neg_add_cancel]

#print axioms ball_contraction
#print axioms weighted_fixed_point
end HBL.V7.Item50
