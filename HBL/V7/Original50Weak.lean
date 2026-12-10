import HBL.V7.Original34TerminalCutoff
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Weak convergence of a concentrating vector in physical L².
No testing against arbitrary discontinuous weights is assumed. -/
noncomputable section
open MeasureTheory Filter
open scoped Topology
namespace HBL.V7.Item50Weak
abbrev X := EuclideanSpace ℝ (Fin 3)
abbrev E := EuclideanSpace ℂ (Fin 3)
abbrev H := MeasureTheory.Lp E 2 (volume : Measure X)

def mask (n : ℕ) (x : X) := min 1 ((n:ℝ)*‖x‖)

theorem mask_range (n : ℕ) (x : X) : 0 ≤ mask n x ∧ mask n x ≤ 1 :=
  ⟨le_min zero_le_one (by positivity), min_le_left _ _⟩

theorem mask_cont (n : ℕ) : Continuous (mask n) :=
  continuous_const.min (continuous_const.mul continuous_norm)

theorem integrable_sq (g : H) : Integrable (fun x => ‖g x‖^2) := by
  simpa only [real_inner_self_eq_norm_sq] using L2.integrable_inner (𝕜:=ℝ) g g

theorem mass (g : H) : (∫ x : X, ‖g x‖^2) = ‖g‖^2 := by
  have h := real_inner_self_eq_norm_sq g
  rw [L2.inner_def] at h
  simpa only [real_inner_self_eq_norm_sq] using h

theorem tested (g : H) {φ : X → ℝ} (hc : Continuous φ)
    (hp : ∀ x, 0 ≤ φ x ∧ φ x ≤ 1) : Integrable (fun x => φ x * ‖g x‖^2) := by
  refine (integrable_sq g).mono'
    (hc.aestronglyMeasurable.mul (integrable_sq g).aestronglyMeasurable) ?_
  filter_upwards with x
  rw [Real.norm_of_nonneg (mul_nonneg (hp x).1 (sq_nonneg _))]
  exact mul_le_of_le_one_left (sq_nonneg _) (hp x).2

theorem vanish (g : H) :
    Tendsto (fun n : ℕ => ∫ x : X, (1-mask n x)*‖g x‖^2) atTop (𝓝 0) := by
  have ha : ∀ n : ℕ, Integrable (fun x => (1-mask n x)*‖g x‖^2) := fun n =>
    tested g (continuous_const.sub (mask_cont n)) (fun x => by
      obtain ⟨h1,h2⟩ := mask_range n x
      exact ⟨sub_nonneg.mpr h2, sub_le_self _ h1⟩)
  have h0 : (∫ _ : X, (0:ℝ)) = 0 := integral_zero _ _
  rw [← h0]
  refine tendsto_integral_of_dominated_convergence _ (fun n => (ha n).aestronglyMeasurable)
    (integrable_sq g) ?_ ?_
  · intro n
    filter_upwards with x
    obtain ⟨h1,h2⟩ := mask_range n x
    rw [Real.norm_of_nonneg (mul_nonneg (sub_nonneg.mpr h2) (sq_nonneg _))]
    exact mul_le_of_le_one_left (sq_nonneg _) (sub_le_self _ h1)
  · filter_upwards [Measure.ae_ne (volume : Measure X) 0] with x hx
    apply tendsto_const_nhds.congr'
    have hp := norm_pos_iff.mpr hx
    filter_upwards [tendsto_natCast_atTop_atTop.eventually
      (eventually_ge_atTop (1/‖x‖))] with n hn
    simp [mask,min_eq_left ((div_le_iff₀ hp).mp hn)]

theorem young (a b δ p : ℝ) (h0 : 0 ≤ p) (h1 : p ≤ 1) :
    2*δ*(a*b) ≤ δ^2*(a^2 + b^2) + ((1-p)*a^2 + p*b^2) := by
  have hleft := mul_nonneg (sub_nonneg.mpr h1) (sq_nonneg (a-δ*b))
  have hright := mul_nonneg h0 (sq_nonneg (b-δ*a))
  have h₁ := mul_nonneg (sub_nonneg.mpr h1) (sq_nonneg (δ*a))
  have h₂ := mul_nonneg h0 (sq_nonneg (δ*b))
  linarith only [hleft,hright,h₁,h₂]

theorem estimate (g u : H) {δ : ℝ} (hd : 0 < δ) (n : ℕ) :
    2*δ*|inner ℝ g u| ≤ δ^2*(‖g‖^2 + ‖u‖^2) +
      ((∫ x : X, (1-mask n x)*‖g x‖^2) + (∫ x : X, mask n x*‖u x‖^2)) := by
  have h₀ : Integrable (fun x => (1-mask n x)*‖g x‖^2) := tested g (continuous_const.sub (mask_cont n)) (fun x =>
    ⟨sub_nonneg.mpr (mask_range n x).2, sub_le_self _ (mask_range n x).1⟩)
  have h₁ := tested u (mask_cont n) (mask_range n)
  have hi := L2.integrable_inner (𝕜:=ℝ) g u
  have hg := integrable_sq g
  have hu := integrable_sq u
  rw [← mass g, ← mass u, L2.inner_def, ← Real.norm_eq_abs]
  refine (mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) (by positivity :
    0 ≤ 2*δ)).trans ?_
  have hsum : Integrable (fun x => δ^2*(‖g x‖^2 + ‖u x‖^2)) :=
    (hg.add hu).const_mul (δ^2)
  have hrest : Integrable (fun x => (1-mask n x)*‖g x‖^2 + mask n x*‖u x‖^2) :=
    h₀.add h₁
  rw [← integral_const_mul, ← integral_add hg hu, ← integral_const_mul,
    ← integral_add h₀ h₁, ← integral_add hsum hrest]
  have hde : Integrable (fun x => 2*δ*‖inner ℝ (g x) (u x)‖) := hi.norm.const_mul (2*δ)
  refine integral_mono hde (show Integrable (fun x => δ^2*(‖g x‖^2 + ‖u x‖^2) +
    ((1-mask n x)*‖g x‖^2 + mask n x*‖u x‖^2)) from hsum.add hrest) ?_
  intro x
  exact (mul_le_mul_of_nonneg_left (norm_inner_le_norm (𝕜:=ℝ) (g x) (u x))
    (by positivity : 0 ≤ 2*δ)).trans
      (young _ _ _ _ (mask_range n x).1 (mask_range n x).2)

theorem weak {ι : Type*} {l : Filter ι} {B : ι → H} {M : ℝ}
    (hb : ∀ᶠ t in l, ‖B t‖ ≤ M)
    (h : ∀ φ : X → ℝ, Continuous φ → (∀ x, |φ x| ≤ 1) → φ 0 = 0 →
      Tendsto (fun t => ∫ x : X, φ x * ‖B t x‖^2) l (𝓝 0)) :
    ∀ g : H, Tendsto (fun t => inner ℝ g (B t)) l (𝓝 0) := by
  intro g
  apply Metric.tendsto_nhds.mpr
  intro ε he
  let δ := ε / (‖g‖^2 + M^2 + 1)
  have hd : 0 < δ := by unfold δ; positivity
  have hq : δ * (‖g‖^2 + M^2 + 1) = ε := div_mul_cancel₀ _ (by positivity)
  obtain ⟨n,hn⟩ := ((vanish g).eventually (gt_mem_nhds
    (show (0:ℝ) < δ^2 by positivity))).exists
  have hu := h (mask n) (mask_cont n) (fun x => by
    rw [abs_of_nonneg (mask_range n x).1]
    exact (mask_range n x).2) (by simp [mask])
  filter_upwards [hb,hu.eventually (gt_mem_nhds
    (show (0:ℝ) < δ^2 by positivity))] with t ht hbt
  rw [Real.dist_eq,sub_zero]
  apply lt_of_mul_lt_mul_left _ (by positivity : 0 ≤ 2*δ)
  refine lt_of_le_of_lt (estimate g (B t) hd n) ?_
  have hn' : (∫ x : X, (1-mask n x)*‖g x‖^2) < δ^2 := hn
  have hb' : (∫ x : X, mask n x*‖B t x‖^2) < δ^2 := hbt
  have hm := pow_le_pow_left₀ (norm_nonneg _) ht 2
  calc
    _ < δ^2*(‖g‖^2 + M^2) + (δ^2 + δ^2) := add_lt_add_of_le_of_lt
      (mul_le_mul_of_nonneg_left (add_le_add le_rfl hm) (sq_nonneg _)) (add_lt_add hn' hb')
    _ ≤ 2*δ*ε := by
      rw [← hq]
      nlinarith only [mul_nonneg (sq_nonneg δ) (add_nonneg (sq_nonneg ‖g‖) (sq_nonneg M))]

#print axioms vanish
#print axioms estimate
#print axioms weak
end HBL.V7.Item50Weak
