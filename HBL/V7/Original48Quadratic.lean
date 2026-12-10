module
public import HBL.V7.Original48Energy

/-! Norm comparison for quadratic energies and decay on the scalar
stable/unstable directions. -/
@[expose] public section
noncomputable section
open Real Set
namespace HBL.V7.Item48

variable {S μ K A B s t : ℝ}

/-- Oscillation of the primitive is the only global integral input. -/
structure Drift (S K : ℝ) where
  R : ℝ → ℝ
  r : ℝ → ℝ
  prim : ∀ u ≥ S, HasDerivAt R (r u) u
  osc : ∀ u ≥ S, ∀ v ≥ u, R v - R u ≤ K

structure Quadratic (S μ K A B : ℝ) (n : ℝ → ℝ) where
  E : ℝ → ℝ
  d : ℝ → ℝ
  drift : Drift S K
  below : ∀ u ≥ S, A * (n u)^2 ≤ E u
  above : ∀ u ≥ S, E u ≤ B * (n u)^2
  diff : ∀ u ≥ S, HasDerivAt E (d u) u
  control : ∀ u ≥ S, |d u| ≤ 2*(μ/u + drift.r u)*E u

def cost (A B K : ℝ) : ℝ := Real.sqrt (exp (2*K)*(2*K)*B/A)

theorem cost_pos (hA : 0 < A) (hB : 0 < B) (hK : 1 ≤ K) : 0 < cost A B K := by
  have hk : 0 < K := by linarith
  unfold cost
  positivity

theorem quadratic_rates {n : ℝ → ℝ} (hn : ∀ u, 0 ≤ n u)
    (hS : 0 < S) (hA : 0 < A) (hB : 0 < B) (hK : 1 ≤ K)
    (w : Quadratic S μ K A B n) (hs : S ≤ s) (ht : s ≤ t) :
    n t ≤ cost A B K*(t/s)^μ*n s ∧ n s ≤ cost A B K*(t/s)^μ*n t := by
  have hk : 0 < K := by linarith
  have h₂ : 1 ≤ 2*K := by linarith
  have hE (u : ℝ) (hu : S ≤ u) : 0 ≤ w.E u :=
    le_trans (mul_nonneg hA.le (sq_nonneg _)) (w.below _ hu)
  let W : Energy S (2*μ) (2*K) w.E :=
    { E := w.E, d := w.d, R := fun u => 2 * w.drift.R u, r := fun u => 2*w.drift.r u
      below := fun _ _ => le_rfl
      above := fun u hu => le_mul_of_one_le_left (hE _ hu) h₂
      diff := w.diff
      prim := fun u hu => (w.drift.prim u hu).const_mul _
      osc := fun u hu v hv => by
        rw [← mul_sub]
        exact mul_le_mul_of_nonneg_left (w.drift.osc u hu v hv) (by norm_num)
      control := fun u hu => by
        rw [mul_div_assoc, ← mul_add]
        exact w.control u hu }
  have hS' := hS.trans_le hs
  have ht' := hs.trans ht
  have hx := div_pos (hS.trans_le ht') hS'
  obtain ⟨hf,hb⟩ := energy_rates hE hS W hs ht
  have h (u v : ℝ) (hu : S ≤ u) (hv : S ≤ v)
      (hp : w.E u ≤ exp (2*K)*(2*K)*(t/s)^(2*μ)*w.E v) :
      n u ≤ cost A B K*(t/s)^μ*n v := by
    apply le_of_sq_le_sq _ (mul_nonneg (mul_nonneg (cost_pos hA hB hK).le
      (Real.rpow_pos_of_pos hx μ).le) (hn v))
    have hy := (w.below _ hu).trans (hp.trans
      (mul_le_mul_of_nonneg_left (w.above _ hv) (by positivity)))
    rw [mul_pow, mul_pow, cost, Real.sq_sqrt (by positivity)]
    rw [mul_comm A] at hy
    rw [← Real.rpow_mul_natCast hx.le, Nat.cast_ofNat, mul_comm μ]
    rw [div_mul_eq_mul_div,div_mul_eq_mul_div,le_div_iff₀ hA]
    linarith only [hy]
  exact ⟨h _ _ ht' hs hf,h _ _ hs ht' hb⟩

/-- A homogeneous scalar channel with a signed instantaneous rate. -/
structure Channel (S rate : ℝ) (U : ℝ → ℝ → ℝ → ℝ) (stable : Bool) where
  e : ℝ → ℝ
  sep : ∀ u ≥ S, rate ≤ e u
  initial : ∀ τ ≥ S, ∀ x, U τ τ x = x
  ode : ∀ τ ≥ S, ∀ x, ∀ u ≥ S,
    HasDerivAt (fun v => U v τ x) ((if stable then -e u else e u) * U u τ x) u

theorem channel_rates {a : ℝ} {U V : ℝ → ℝ → ℝ → ℝ}
    (hU : Channel S a U false) (hV : Channel S a V true) (hs : S ≤ s) (ht : s ≤ t) :
    (∀ x, ‖U s t x‖ ≤ exp (-a*(t-s))*‖x‖) ∧
    (∀ x, ‖V t s x‖ ≤ exp (-a*(t-s))*‖x‖) := by
  have ht' := hs.trans ht
  have slope (b u : ℝ) (_ : S ≤ u) : HasDerivAt (fun v => b*v) b u := by
    simpa only [mul_one] using (hasDerivAt_id' u).const_mul b
  constructor
  · intro x
    have hd (u : ℝ) (hu : S ≤ u) : HasDerivAt (fun v => (U v t x)^2)
        (2*hU.e u*(U u t x)^2) u := by
      convert (hU.ode t ht' x u hu).pow 2 using 1
      simp
      ring
    have h := backward hd (slope (2*a)) (fun u hu =>
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hU.sep u hu)
        (show 0 ≤ (2:ℝ) by norm_num)) (sq_nonneg _)) hs ht
    rw [hU.initial t ht'] at h
    apply le_of_sq_le_sq _ (mul_nonneg (exp_pos _).le (norm_nonneg _))
    rw [mul_pow,Real.norm_eq_abs,Real.norm_eq_abs,sq_abs,sq_abs,sq (exp _),← exp_add]
    rw [show -a*(t-s)+ -a*(t-s) = 2*a*s-2*a*t by ring]
    exact h
  · intro x
    have hd (u : ℝ) (hu : S ≤ u) : HasDerivAt (fun v => (V v s x)^2)
        (2*(-hV.e u)*(V u s x)^2) u := by
      convert (hV.ode s hs x u hu).pow 2 using 1
      simp
      ring
    have h := forward hd (slope (2*(-a))) (fun u hu =>
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (neg_le_neg (hV.sep u hu))
        (show 0 ≤ (2:ℝ) by norm_num)) (sq_nonneg _)) hs ht
    rw [hV.initial s hs] at h
    apply le_of_sq_le_sq _ (mul_nonneg (exp_pos _).le (norm_nonneg _))
    rw [mul_pow,Real.norm_eq_abs,Real.norm_eq_abs,sq_abs,sq_abs,sq (exp _),← exp_add]
    rw [show -a*(t-s)+ -a*(t-s) = 2*(-a)*t-2*(-a)*s by ring]
    exact h

#print axioms cost_pos
#print axioms quadratic_rates
#print axioms channel_rates
end HBL.V7.Item48
