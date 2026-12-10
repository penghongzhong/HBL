module
public import HBL.V7.Original50Order
import all HBL.V7.Original35Corrected

/-! Building the coupled model after the weight and time are chosen.
Only the diagonal integral realization is needed in the input. -/
@[expose] public section
noncomputable section
open Set Filter MeasureTheory
namespace HBL.V7.Item50
open Item46 Item49 Original38 Item35
universe u

structure Uncoupled (X E : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (S m μ e C : ℝ) (P : ℝ → Op E)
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
  closed : ∀ f, admissible f → ∀ x, admissible (fun s => f s + P s (ev s x))

variable {E Ω D F P : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace Ω] [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup P] [NormedSpace ℝ P]
  {d₀ ν κ θ M H p N μ C q e J L : ℝ} {z : Radiation}
  {V₀ : Op E} {K₀ W : ℝ → Op E}

/-- At the SAME truncation order select a weight, an intermediate coupling
bound, and a common late threshold for the projected equation and the ball. -/
theorem normalized_at_order (A : Item41.Factors E D F P)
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
        (∀ x, ‖x‖ ≤ r → T.admissible (source A T.ev R V x)) →
        ∃! x, ‖x‖ ≤ r ∧
          (∀ s ≥ S, T.ev s x = T.toSplit.D
            (fun t => source A T.ev R V x t + U t (T.ev t x)) s) ∧
          (∀ s ≥ S, R s + (T.L₀ x s - U s (T.ev s x)) + A.Q (V s) (T.ev s x) = 0) := by
  obtain ⟨m,b,D₀,h1,hm,h3,hb,hb',gap,hd,ht⟩ :=
    at_order.{u} A G Z hν hk hH hq hc he hL hN hg U hU hr
  refine ⟨m,b,D₀,h1,hm,h3,hb,hb',gap,hd,?_⟩
  filter_upwards [ht] with S hS
  refine ⟨hS.1,hS.2.1,?_⟩
  intro r X _ _ _ T V R hv hR ha
  let B : Model X E S m μ e C b := {
    toSplit := T.toSplit
    ev := T.ev
    upper := T.upper
    lower := T.lower
    admissible := T.admissible
    finite := T.finite
    meas := T.meas
    L₀ := T.L₀
    realize := T.realize
    P := U
    hb := hb'
    coeff := hS.2.1
    closed := T.closed
    gap := gap }
  obtain ⟨x,⟨hx,heq,hh⟩,hu⟩ := hS.2.2 X B rfl V R hv hR ha
  have hnorm := (B.equation (ha x hx)).1
  rw [heq] at hnorm
  refine ⟨x,⟨hx,hnorm,hh⟩,?_⟩
  rintro y ⟨hy,hn,hy'⟩
  exact hu y ⟨hy,(B.unique (ha y hy) hn).symm,hy'⟩

#print axioms normalized_at_order
end HBL.V7.Item50
