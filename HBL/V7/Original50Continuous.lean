module
public import HBL.V7.Original50Normalized
import all HBL.V7.Original35Corrected

/-! A concrete choice of forcing class. Time continuity and the spatial
bilinear factorization imply the source conditions on the final ball. -/
@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace HBL.V7.Item50
open Item46 Item49 Original38 Item35
universe u

variable {E Ω D F P : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace Ω] [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup P] [NormedSpace ℝ P]
  {d₀ ν κ θ M H p N μ C q e J L : ℝ} {z : Radiation}
  {V₀ : Op E} {K₀ W : ℝ → Op E}

def Ct (S m : ℝ) (f : ℝ → E) : Prop :=
  ContinuousOn f (Ici S) ∧ ∃ a : ℝ, 0 ≤ a ∧ Bound S m f a

omit [InnerProductSpace ℝ E] in
lemma ct_add {u v : ℝ → E} {S m : ℝ} (hS : 0 < S)
    (hu : Ct S m u) (hv : Ct S m v) : Ct S m (fun t => u t + v t) := by
  obtain ⟨u',a,ha,h⟩ := hu
  obtain ⟨v',b,hb,k⟩ := hv
  refine ⟨u'.add v',a+b,add_nonneg ha hb,?_⟩
  intro t ht
  have hpos := hS.trans_le ht
  exact (mul_le_mul_of_nonneg_left (norm_add_le _ _) (Real.rpow_pos_of_pos hpos _).le).trans
    (by rw [mul_add]; exact add_le_add (h _ ht) (k _ ht))

variable {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X] {S m b : ℝ}
  {ev : ℝ → X →L[ℝ] E} {U : ℝ → Op E}

theorem ct_coupling (hS : 0 < S) (hb : 0 ≤ b)
    (heval : ∀ s ≥ S, ∀ x, s^m * ‖ev s x‖ ≤ ‖x‖)
    (hp : ∀ s ≥ S, ∀ y, s*‖U s y‖ ≤ b*‖y‖)
    (hc : ∀ x, ContinuousOn (fun s => U s (ev s x)) (Ici S))
    {f : ℝ → E} (hf : Ct S m f) (x : X) :
    Ct S m (fun s => f s + U s (ev s x)) := by
  refine ct_add hS hf ⟨hc x,b*‖x‖,by positivity,?_⟩
  intro s hs
  have h := hS.trans_le hs
  rw [Real.rpow_add h, Real.rpow_one,mul_assoc]
  refine (mul_le_mul_of_nonneg_left (hp s hs _) (Real.rpow_pos_of_pos h m).le).trans ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (heval _ hs x) hb

theorem ct_source (A : Item41.Factors E D F P) (hS : 0 < S) (hm : 1 ≤ m)
    (hL : 0 ≤ L) {V R : ℝ → E} (hv : ∀ s ≥ S, ‖V s‖ ≤ L)
    (vc : ContinuousOn V (Ici S)) (hr : Ct S m R)
    (heval : ∀ s ≥ S, ∀ x, s^m * ‖ev s x‖ ≤ ‖x‖)
    (x : X) (hc : ContinuousOn (fun t => ev t x) (Ici S)) (hx : ‖x‖ ≤ S^m) :
    Ct S m (source A ev R V x) := by
  obtain ⟨c,hc',h⟩ := A.weighted_remainder L hL
  obtain ⟨rc,a,ha,hr'⟩ := hr
  refine ⟨?_,a + c*S^(1-m)*‖x‖^2,by positivity,?_⟩
  · unfold source Item41.Factors.Q Item41.Factors.N Item41.Factors.linearPart
      Item41.Factors.dQuartic Item41.Factors.dCubic Item41.Factors.dSquare
      Item41.Factors.cubic Item41.Factors.quartic Item41.Factors.square
    fun_prop
  intro s hs
  have hpos := hS.trans_le hs
  have hp := (h hS hs hm (show ‖x‖+0 ≤ S^m by simpa using hx)
    (V s) (ev s x) 0 (hv s hs) (heval s hs x) (by simp)
      (show s^m * ‖ev s x - 0‖ ≤ ‖x‖ by simpa using heval s hs x)).1
  unfold source
  refine (mul_le_mul_of_nonneg_left (norm_sub_le _ _) (Real.rpow_pos_of_pos hpos _).le).trans ?_
  rw [norm_neg,mul_add]
  exact add_le_add (hr' s hs) hp

theorem continuous_at_order (A : Item41.Factors E D F P)
    (G : Hessian E Ω d₀ ν κ p z V₀ K₀ W) (Z : Exterior z ν θ M H)
    (hν : 1 < ν) (hk : 0 ≤ κ) (hH : 0 ≤ H) (hq : 0 ≤ q) (hc : 0 < C)
    (he : 0 < e) (hL : 0 ≤ L)
    (hN : 2 < N) (hg : μ+4*C*q < N-1)
    (U : ℝ → Op E) (hU : ∀ᶠ s in atTop, ‖U s‖ ≤ q/s + J*shortSize ν κ z V₀ K₀ W s)
    {R₀ : Item47.Field} (hr : Item45.errorBound R₀ N) :
    ∃ m b D₀ : ℝ, 1 ≤ m ∧ μ < m ∧ m+1 < N ∧ q < b ∧ 0 ≤ b ∧
      4*C*b ≤ m-μ ∧ 0 < D₀ ∧ ∀ᶠ S : ℝ in atTop,
      2*m-μ ≤ e*S ∧ (∀ s ≥ S, ∀ x : E, s*‖U s x‖ ≤ b*‖x‖) ∧
      let r := 2*(2*Item49.gain m μ C)*(D₀*S^(m+1-N))
      ∀ (X : Type u) [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
        (T : Uncoupled X E S m μ e C U) (V R : ℝ → E),
        (∀ s ≥ S, ‖V s‖ ≤ L) → (∀ s ≥ S, ‖R s‖ ≤ xNorm (R₀ s)) →
        ContinuousOn V (Ici S) → ContinuousOn R (Ici S) →
        (∀ x, ContinuousOn (fun t => T.ev t x) (Ici S)) →
        (∀ f, Ct S m f → T.admissible f) →
        ∃! x, ‖x‖ ≤ r ∧
          (∀ s ≥ S, T.ev s x = T.toSplit.D
            (fun t => source A T.ev R V x t + U t (T.ev t x)) s) ∧
          (∀ s ≥ S, R s + (T.L₀ x s - U s (T.ev s x)) + A.Q (V s) (T.ev s x) = 0) := by
  obtain ⟨m,b,D₀,h1,hm,h3,hb,hb',gap,hd,ht⟩ :=
    normalized_at_order.{u} A G Z hν hk hH hq hc he hL hN hg U hU hr
  obtain ⟨D₁,hpos,_,hs⟩ := Item47.source_order hr h3
  have hdec : Tendsto (fun S : ℝ => 2*(2*Item49.gain m μ C)*(D₀*S^(m+1-N))) atTop (𝓝 0) := by
    have h := tendsto_rpow_neg_atTop (sub_pos.mpr h3)
    simpa only [neg_sub,mul_zero] using (h.const_mul D₀).const_mul (2*(2*Item49.gain m μ C))
  refine ⟨m,b,D₀,h1,hm,h3,hb,hb',gap,hd,?_⟩
  filter_upwards [ht,eventually_ge_atTop (1:ℝ),hdec.eventually (gt_mem_nhds one_pos)]
    with S hS hS1 hr1
  refine ⟨hS.1,hS.2.1,?_⟩
  intro r X _ _ _ T V R hv hR vc rc ec hclass
  refine hS.2.2 X T V R hv hR ?_
  intro x hx
  have hS0 := one_pos.trans_le hS1
  have hct : Ct S m R := by
    refine ⟨rc,D₁*S^(m+1-N),by positivity,?_⟩
    intro s hss
    exact (mul_le_mul_of_nonneg_left (hR s hss)
      (Real.rpow_pos_of_pos (hS0.trans_le hss) _).le).trans (hs S hS1 s hss)
  have hxs : ‖x‖ ≤ S^m := (hx.trans (le_of_lt hr1)).trans
    (Real.one_le_rpow hS1 (zero_le_one.trans h1))
  exact hclass _ (ct_source A hS0 h1 hL hv vc hct T.upper x (ec x) hxs)

#print axioms ct_add
#print axioms ct_coupling
#print axioms ct_source
#print axioms continuous_at_order
end HBL.V7.Item50
