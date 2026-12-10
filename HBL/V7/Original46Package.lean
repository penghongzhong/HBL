module
public import HBL.V7.Original46Pullback
public import HBL.V7.Original46Coupling

/-! Conditional estimate for the physical residual and the genuine exterior
monopole at one prescribed order. Nothing in the statement constructs the
remote coefficient list or the Hessian realization. -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
namespace HBL.V7.Item46
open Item45 Original38

variable {E Ω : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace Ω]
  {D ν κ θ M H p B N : ℝ} {z : Radiation} {V : Op E} {K W : ℝ → Op E}

theorem original46_corrected (hν : 1 < ν) (hk : 0 ≤ κ)
    (F : Exterior z ν θ M H) (G : Hessian E Ω D ν κ p z V K W)
    {P : Shape} (hN : 0 ≤ N) (ht : N ≤ B + 2*exponent ν)
    (hP : Envelopes (B+5/2*exponent ν) (exponent ν) P ∨
      CompactRows (B+5/2*exponent ν) (exponent ν) P) :
    let U := moving ν κ z V K W
    Rows (B+5/2*exponent ν) (exponent ν) P ∧
    Item40.controlled (pulled ν B P) (-N) ∧ errorBound (pulled ν B P) N ∧
    IntegrableOn (fun t => (d ν κ z t)^2) (Ioi 256) ∧
    ∃ C : ℝ, 0 ≤ C ∧ IntegrableOn (fun s : ℝ => C*s^(-1-p)) (Ioi 256) ∧
      ∀ s ≥ 256,
        d ν κ z s = κ * potential (lengthScale ν s) (z s) 0 ∧
        DifferentiableAt ℝ (d ν κ z) s ∧
        0 ≤ d ν κ z s ∧
        d ν κ z s ≤ (2*ν)^(-exponent ν) * (κ*M) * s^(-exponent ν) ∧
        |s * deriv (d ν κ z) s| ≤ (H + exponent ν) * d ν κ z s ∧
        K s = d ν κ z s • V + U s + W s ∧
        DifferentiableAt ℝ U s ∧ size U W s ≤ C*s^(-1-p) := by
  intro U
  have h := hP.elim Envelopes.rows CompactRows.rows
  obtain ⟨hr,he⟩ := residual hν hN ht h
  obtain ⟨C,hC,hi,hc⟩ := G.decay F hν hk
  refine ⟨h,hr,he,F.square hν hk,C,hC,hi,?_⟩
  intro s hs
  obtain ⟨a,b,c,d₁,e⟩ := F.slow hν hk hs
  exact ⟨a,b,c,d₁,e,hc s hs⟩

/-- Choose the gap for a prescribed weight. The late threshold is taken
only after fixing the coefficient bound used by item 49. -/
theorem threshold (G : Hessian E Ω D ν κ p z V K W) (F : Exterior z ν θ M H)
    (hν : 1 < ν) (hk : 0 ≤ κ) (hH : 0 ≤ H)
    {q J C m μ e : ℝ} (hq : 0 ≤ q) (hc : 0 < C) (he : 0 < e)
    (hm : μ+4*C*q < m) (P : ℝ → Op E)
    (hP : ∀ᶠ s in atTop, ‖P s‖ ≤ q/s + J*shortSize ν κ z V K W s) :
    μ < m ∧ ∃ b, q < b ∧ 0 ≤ b ∧ 4*C*b ≤ m-μ ∧
      ∀ᶠ S : ℝ in atTop, 2*m-μ ≤ e*S ∧ ∀ s ≥ S, ∀ x : E, s*‖P s x‖ ≤ b*‖x‖ := by
  have h : q < (m-μ)/(4*C) := (lt_div_iff₀' (by positivity : 0 < 4*C)).2 (by linarith)
  obtain ⟨b,hb,hb'⟩ := exists_between h
  refine ⟨by linarith [mul_nonneg hc.le hq],b,hb,hq.trans hb.le,
    ((lt_div_iff₀' (by positivity : 0 < 4*C)).1 hb').le,?_⟩
  filter_upwards [eventually_ge_atTop ((2*m-μ)/e),coupling G F hν hk hH hb P hP]
    with S hS hs
  exact ⟨(div_le_iff₀' he).1 hS,hs⟩

#print axioms threshold
#print axioms original46_corrected
end HBL.V7.Item46
