module
public import HBL.V7.Original49Inverse
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! First choose the weight and the available order. Then one starting
threshold works for every realized diagonal model with these constants. -/
@[expose] public section
noncomputable section
open Filter
open scoped Topology
namespace HBL.V7.Item50
universe u
open Item49
variable {E D F P : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup D] [NormedSpace ℝ D] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- Unlike solving separately at each S with an unspecified constant, this
gives a single late-time threshold even when the complete path space varies with S. -/
theorem late_construction (A : Item41.Factors E D F P)
    {M m μ e C b : ℝ} (hM : 0 ≤ M) (hm : 1 ≤ m)
    {d : ℝ → ℝ} (hd : Tendsto d atTop (𝓝 0)) :
    let K := 2*gain m μ C
    ∀ᶠ S in atTop, ∀ (X : Type u) [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
      (H : Model X E S m μ e C b) (V R : ℝ → E),
      (∀ s ≥ S, ‖V s‖ ≤ M) → 0 ≤ d S → Bound S m R (d S) →
      (∀ x, ‖x‖ ≤ 2*K*d S → H.admissible (source A H.ev R V x)) →
      ∃! x, ‖x‖ ≤ 2*K*d S ∧ H.solve (source A H.ev R V x) = x ∧
        (∀ s ≥ S, R s + H.L x s + A.Q (V s) (H.ev s x) = 0) := by
  intro K
  obtain ⟨L,hL,hq⟩ := A.weighted_remainder M hM
  have hf : Tendsto (fun S => 2*K*d S) atTop (𝓝 0) := by
    simpa using hd.const_mul (2*K)
  have hf' := hf.add hf
  rw [zero_add] at hf'
  have hg := (hf'.const_mul L).const_mul K
  rw [mul_zero,mul_zero] at hg
  filter_upwards [eventually_ge_atTop (1:ℝ),hf'.eventually (gt_mem_nhds one_pos),
    hg.eventually (gt_mem_nhds (show (0:ℝ) < 1/2 by norm_num))] with S hs hr hc
  intro X _ _ _ H V R hv hb hR ha
  let r := 2*K*d S
  have hK : 0 ≤ K := mul_nonneg (by norm_num) H.gain_nonneg
  have hr0 : 0 ≤ r := by unfold r;positivity
  have hS := one_pos.trans_le hs
  have hsmall : K*(L*S^(1-m)*(r+r)) ≤ 1/2 := by
    have ht : S^(1-m) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hs (by linarith)
    calc
      _ ≤ K*(L*1*(r+r)) := by gcongr
      _ ≤ _ := by rw [mul_one]; exact le_of_lt hc
  have ht : r+r ≤ S^m := (show r+r < 1 from hr).le.trans
    (Real.one_le_rpow hs (le_trans zero_le_one hm))
  let G := H.toGreen
  let T := fun x => H.solve (source A H.ev R V x)
  have hz : ‖T 0‖ ≤ r/2 := by
    have h0 (s : ℝ) : A.Q (V s) 0 = 0 := by rw [A.Q_eq];simp [Item41.remainder]
    refine le_trans (G.estimate _ (ha 0 (by rw [norm_zero]; exact hr0)) _ hb ?_) ?_
    · intro s h
      simpa [source,h0] using hR s h
    change 2*gain m μ C*d S ≤ 2*K*d S/2
    unfold K
    exact le_of_eq (by ring)
  have hl (x y : X) (hx : ‖x‖ ≤ r) (hy : ‖y‖ ≤ r) :
      ‖T x - T y‖ ≤ 1/2 * ‖x-y‖ := by
    apply le_trans _ (mul_le_mul_of_nonneg_right hsmall (norm_nonneg (x-y)))
    rw [mul_assoc K]
    refine G.difference _ _ (ha _ hx) (ha _ hy) _ (by positivity) ?_
    intro s h
    have hxy := H.upper s h (x-y)
    rw [map_sub] at hxy
    have hu := (hq hS h hm ht _ _ _ (hv s h)
      ((H.upper s h x).trans hx) ((H.upper s h y).trans hy) hxy).2
    unfold source
    rw [sub_sub_sub_cancel_left,norm_sub_rev]
    exact hu
  obtain ⟨x,⟨hx,heq⟩,hu⟩ := ball_contraction T hr0 hz hl
  refine ⟨x,⟨hx,heq,?_⟩,fun y hy => hu y ⟨hy.1,hy.2.1⟩⟩
  intro s h
  have he := (H.equation (ha _ hx)).2 s h
  change H.L (T x) s = _ at he
  rw [heq] at he
  rw [he,source,← add_sub_assoc,add_neg_cancel,zero_sub,neg_add_cancel]

#print axioms late_construction
end HBL.V7.Item50
