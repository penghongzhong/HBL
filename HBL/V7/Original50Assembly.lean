module
public import HBL.V7.Original47Bundle
public import HBL.V7.Original50Late
import all HBL.V7.Original35Corrected

/-! Feed the radial output of assembly to the constructed right inverse
and return the decaying correction to physical time. -/
@[expose] public section
noncomputable section
open Set Filter
open scoped Topology
namespace HBL.V7.Item50
universe u
open Item35 Item40 Item49 Original38 PhysicalReturn

theorem parameters (μ C b : ℝ) {e : ℝ} (he : 0 < e) :
    ∃ m : ℝ, ∃ N : ℕ, 1 ≤ m ∧ μ < m ∧ 4*C*b ≤ m-μ ∧ m+1 < (N : ℝ) ∧
      ∀ᶠ S : ℝ in atTop, 2*m-μ ≤ e*S := by
  let m := max 1 (max (μ+1) (μ+4*C*b))
  have h : max (μ+1) (μ+4*C*b) ≤ m := le_max_right _ _
  obtain ⟨N,hN⟩ := exists_nat_gt (m+1)
  refine ⟨m,N,le_max_left _ _,?_,?_,hN,?_⟩
  · linarith [le_trans (le_max_left _ _) h]
  · linarith [le_trans (le_max_right _ _) h]
  filter_upwards [eventually_ge_atTop ((2*m-μ)/e)] with S hS
  rw [mul_comm e S]
  exact (div_le_iff₀ he).mp hS

theorem assembly_to_ball {E D F P : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup D] [NormedSpace ℝ D] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup P] [NormedSpace ℝ P] (A : Item41.Factors E D F P)
    {M m N : ℝ} (hM : 0 ≤ M) (hm : 1 ≤ m) (hn : m+1 < N)
    (μ e C b : ℝ) {R₀ : Item47.Field} (hr : Item45.errorBound R₀ N) :
    let K := 2*Item49.gain m μ C
    ∃ D₀ : ℝ, 0 < D₀ ∧ ∀ᶠ S : ℝ in atTop,
      ∀ (X : Type u) [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
      (H : Model X E S m μ e C b) (V R : ℝ → E),
      (∀ s ≥ S, ‖V s‖ ≤ M) → (∀ s ≥ S, ‖R s‖ ≤ xNorm (R₀ s)) →
      (∀ x, ‖x‖ ≤ 2*K*(D₀*S^(m+1-N)) → H.admissible (source A H.ev R V x)) →
      ∃! x, ‖x‖ ≤ 2*K*(D₀*S^(m+1-N)) ∧ H.solve (source A H.ev R V x) = x ∧
        (∀ s ≥ S, R s + H.L x s + A.Q (V s) (H.ev s x) = 0) := by
  intro K
  obtain ⟨d,hd,ht,hord⟩ := Item47.source_order hr hn
  refine ⟨d,hd,?_⟩
  have h := late_construction.{u} A (μ := μ) (e := e) (C := C) (b := b) hM hm ht
  filter_upwards [eventually_ge_atTop (1:ℝ),h] with S hS hs
  intro X _ _ _ H V R hv hR ha
  have hsp := one_pos.trans_le hS
  refine hs X H V R hv (by positivity) ?_ ha
  intro s hss
  exact (mul_le_mul_of_nonneg_left (hR s hss)
    (Real.rpow_pos_of_pos (hsp.trans_le hss) _).le).trans (hord S hS s hss)

theorem correction_limit {ν m B : ℝ} (hν : 1 < ν) (hm : 1 ≤ m)
    (q : Item47.Field) (h : ∀ᶠ s : ℝ in atTop, valid (q s) ∧ s^m*xNorm (q s) ≤ B)
    (z : ℝ → ℂ) (hz : ∀ s, ‖z s‖ = 1) (T : ℝ) :
    let u := Item47.oscillate z (fun s => back ν s (q s))
    Tendsto (fun t => xNorm (u (Item47.clock T ν t))) (𝓝[<] T) (𝓝 0) := by
  intro u
  suffices Item47.Decays (fun s => back ν s (q s)) from
    (this.oscillate hz).2.comp (Item47.clock_limit hν T)
  have hv : 0 < ν := by linarith
  have hx : exponent ν < m := by
    unfold exponent
    rw [div_lt_iff₀ (by positivity : 0 < 4*ν)]
    nlinarith
  have ha := (tendsto_rpow_neg_atTop (show 0 < m by linarith)).const_mul B
  have hb := (tendsto_rpow_neg_atTop (sub_pos.mpr hx)).const_mul ((2*ν)^(exponent ν)*B)
  rw [mul_zero] at ha
  rw [mul_zero] at hb
  have hab := ha.add hb
  rw [add_zero] at hab
  refine ⟨?_,tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hab
    (Eventually.of_forall fun _ => Real.sqrt_nonneg _) ?_⟩
  · filter_upwards [h,eventually_ge_atTop (1:ℝ)] with s hs h1
    exact Item47.back_valid hν h1 hs.1
  filter_upwards [h,eventually_ge_atTop (1:ℝ)] with s hs h1
  have hsp := one_pos.trans_le h1
  have hl : 0 < lam ν s := by unfold lam; positivity
  have hq : xNorm (q s) ≤ B*s^(-m) := by
    rw [Real.rpow_neg hsp.le,← div_eq_mul_inv,le_div_iff₀ (Real.rpow_pos_of_pos hsp m),mul_comm]
    exact hs.2
  obtain ⟨_,_,h2,h3⟩ := scaling hν h1 hs.1
  apply (xNorm_add _).trans
  rw [h2,h3]
  refine add_le_add ((Item45.h_le _ _ (.inl rfl)).trans hq) ?_
  apply (mul_le_mul_of_nonneg_left ((Item45.h_le _ _ (.inr rfl)).trans hq) hl.le).trans_eq
  unfold lam
  rw [Real.mul_rpow (by positivity : 0 ≤ 2*ν) hsp.le,neg_sub,Real.rpow_sub hsp,Real.rpow_neg hsp.le]
  ring

#print axioms parameters
#print axioms assembly_to_ball
#print axioms correction_limit
end HBL.V7.Item50
