module
public import HBL.V7.Original46Package
public import HBL.V7.Original50Assembly
import all HBL.V7.Original35Corrected

/-! The order can be tested after constructing the profile at that order.
No uniformity in the other truncation constants is needed for this choice. -/
@[expose] public section
noncomputable section
open Set Filter
open scoped Topology
namespace HBL.V7.Item50
open Item46 Item49 Original38 Item35
universe u

theorem order_iff (N μ C q : ℝ) :
    (∃ m : ℝ, 1 ≤ m ∧ μ+4*C*q < m ∧ m+1 < N) ↔
      2 < N ∧ μ+4*C*q < N-1 := by
  constructor
  · rintro ⟨m,h1,h2,h3⟩
    constructor <;> linarith
  · rintro ⟨h,h'⟩
    obtain ⟨m,ha,hb⟩ := exists_between
      (max_lt (show 1 < N-1 by linarith) h')
    exact ⟨m,le_trans (le_max_left _ _) ha.le, (le_max_right _ _).trans_lt ha,by linarith⟩

theorem many_orders (μ C q : ℕ → ℝ) {α B : ℝ} (ha : α < 1)
    (h : ∀ᶠ N in atTop, μ N+4*C N*q N ≤ α*(N:ℝ)+B) :
    ∀ᶠ N : ℕ in atTop, ∃ m : ℝ, 1 ≤ m ∧ μ N+4*C N*q N < m ∧ m+1 < (N:ℝ) := by
  obtain ⟨n,hn⟩ := exists_nat_gt (max 2 ((B+1)/(1-α)))
  filter_upwards [eventually_ge_atTop n,h] with N hN hb
  have hh := hn.trans_le (show (n:ℝ) ≤ N by exact_mod_cast hN)
  have h' := (div_lt_iff₀ (by linarith : 0 < 1-α)).mp ((le_max_right _ _).trans_lt hh)
  exact (order_iff _ _ _ _).mpr ⟨(le_max_left _ _).trans_lt hh,by linarith⟩

variable {E Ω D F P : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace Ω] [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup P] [NormedSpace ℝ P]
  {d₀ ν κ θ M H p N μ C q e J L : ℝ} {z : Radiation}
  {V₀ : Op E} {K₀ W : ℝ → Op E}

/-- At the SAME truncation order select a weight, an intermediate coupling
bound, and a common late threshold for the projected equation and the ball. -/
theorem at_order (A : Item41.Factors E D F P)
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
        (T : Model X E S m μ e C b), T.P = U → ∀ V R : ℝ → E,
        (∀ s ≥ S, ‖V s‖ ≤ L) → (∀ s ≥ S, ‖R s‖ ≤ xNorm (R₀ s)) →
        (∀ x, ‖x‖ ≤ r → T.admissible (source A T.ev R V x)) →
        ∃! x, ‖x‖ ≤ r ∧ T.solve (source A T.ev R V x) = x ∧
          (∀ s ≥ S, R s + T.L x s + A.Q (V s) (T.ev s x) = 0) := by
  obtain ⟨m,h1,h2,h3⟩ := (order_iff N μ C q).mpr ⟨hN,hg⟩
  obtain ⟨hm,b,hb,hb',gap,ht⟩ := threshold G Z hν hk hH hq hc he h2 U hU
  obtain ⟨D₀,hd,hl⟩ := assembly_to_ball.{u} A hL h1 h3 μ e C b hr
  refine ⟨m,b,D₀,h1,hm,h3,hb,hb',gap,hd,?_⟩
  filter_upwards [ht,hl] with S hS hs
  refine ⟨hS.1,hS.2,?_⟩
  intro r X _ _ _ T _
  exact hs X T

#print axioms order_iff
#print axioms many_orders
#print axioms at_order
end HBL.V7.Item50
