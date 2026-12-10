module
public import HBL.V7.Original36Kummer

/-!
Bridge to item 36 using ordinary derivatives with oscillatory losses.
On the far half-line the allowed order of derivative j is j-d₀, not -d₀-j.
At the near endpoint the second and third derivatives may be singular.
-/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped Topology
namespace HBL.V7.Item36

structure OscSymbol (f : ℝ → ℂ) (d₀ C : ℝ) extends Regular f where
  ddd : ∀ r : ℝ, 0 < r → DifferentiableAt ℝ (deriv (deriv f)) r
  c3 : ContinuousOn (deriv (deriv (deriv f))) (Ioi 0)
  estimates : ∀ r : ℝ, 0 < r →
    ‖f r‖ ≤ C*(r+1)^(-d₀) ∧
    ‖deriv f r‖ ≤ C*(r+1)^(1-d₀) ∧
    ‖deriv (deriv f) r‖ * r ≤ C*(r+1)^(3-d₀) ∧
    ‖deriv (deriv (deriv f)) r‖ * r^2 ≤ C*(r+1)^(5-d₀)

private theorem derivs {f : ℝ → ℂ} {d₀ C : ℝ} (hf : OscSymbol f d₀ C) :
    Regular (euler f) ∧ ∀ r : ℝ, 0 < r →
      deriv (euler f) r = deriv f r + (r : ℂ)*deriv (deriv f) r ∧
      deriv (deriv (euler f)) r = 2*deriv (deriv f) r + (r : ℂ)*deriv (deriv (deriv f)) r := by
  have h1 (r : ℝ) (hr : 0 < r) : HasDerivAt (euler f)
      (deriv f r + (r : ℂ)*deriv (deriv f) r) r := by
    unfold euler
    simpa only [Complex.ofReal_one, one_mul]
      using ((hasDerivAt_id' r).ofReal_comp).fun_mul (hf.dd r hr).hasDerivAt
  have h2 (r : ℝ) (hr : 0 < r) : HasDerivAt (deriv (euler f))
      (2*deriv (deriv f) r + (r : ℂ)*deriv (deriv (deriv f)) r) r := by
    have u := (hf.dd r hr).hasDerivAt.fun_add
      (((hasDerivAt_id' r).ofReal_comp).fun_mul (hf.ddd r hr).hasDerivAt)
    simp only [Complex.ofReal_one, one_mul, ← add_assoc, ← two_mul] at u
    apply u.congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds hr] with y hy using (h1 y hy).deriv
  exact ⟨⟨fun r hr => (h1 r hr).differentiableAt, fun r hr => (h2 r hr).differentiableAt⟩,
    fun r hr => ⟨(h1 r hr).deriv,(h2 r hr).deriv⟩⟩

private theorem weights {f : ℝ → ℂ} {d₀ C r : ℝ} (hf : OscSymbol f d₀ C) (hC : 0 < C)
    (hr : 0 < r) :
    ‖f r‖ ≤ C*(r+1)^(5-d₀) ∧
    ‖deriv f r‖*(r+1) ≤ C*(r+1)^(5-d₀) ∧
    ‖deriv (deriv f) r‖*r*(r+1) ≤ C*(r+1)^(5-d₀) ∧
    ‖deriv (deriv (deriv f)) r‖ * r^2 ≤ C*(r+1)^(5-d₀) := by
  obtain ⟨u,v,w,z⟩ := hf.estimates r hr
  have h : 1 ≤ r+1 := by linarith
  have bound (a : ℝ) (ha : a ≤ 5-d₀) : C*(r+1)^a ≤ C*(r+1)^(5-d₀) :=
    mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le h ha) hC.le
  have aux (x a : ℝ) (hx : x ≤ C*(r+1)^a) (ha : a+1 ≤ 5-d₀) :
      x*(r+1) ≤ C*(r+1)^(5-d₀) := by
    refine (mul_le_mul_of_nonneg_right hx (by linarith : 0 ≤ r+1)).trans ?_
    rw [mul_assoc, ← Real.rpow_add_one (by linarith : r+1 ≠ 0)]
    exact bound _ ha
  exact ⟨u.trans (bound _ (by linarith)),aux _ _ v (by linarith),aux _ _ w (by linarith),z⟩

theorem endpoint_of_osc {f : ℝ → ℂ} {d₀ C : ℝ} (hf : OscSymbol f d₀ C)
    (hd : 11/2 < d₀) (hC : 0 < C) : Endpoint f := by
  obtain ⟨hreg,hjet⟩ := derivs hf
  have hc2 : ContinuousOn (deriv (deriv f)) (Ioi 0) :=
    fun r hr => (hf.ddd r hr).continuousAt.continuousWithinAt
  refine ⟨d₀-5,3*C,by linarith,by positivity,⟨hf.toRegular,hc2,?_⟩,⟨hreg,?_,?_⟩⟩
  · intro r hr
    obtain ⟨u,v,w,_⟩ := weights hf hC hr
    have wd : ‖deriv (deriv f) r‖ * r ≤ C*(r+1)^(5-d₀) := by
      exact (le_mul_of_one_le_right (by positivity) (by linarith : 1 ≤ r+1)).trans w
    have h : C*(r+1)^(5-d₀) ≤ 3*C*(r+1)^(-(d₀-5)) := by
      rw [show -(d₀-5) = 5-d₀ by ring]
      exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    exact ⟨u.trans h,v.trans h,wd.trans h⟩
  · apply (((continuousOn_const (c := (2:ℂ))).mul hc2).add
      (Complex.continuous_ofReal.continuousOn.mul hf.c3)).congr
    exact fun x hx => (hjet x hx).2
  intro r hr
  obtain ⟨_,v,w,z⟩ := weights hf hC hr
  have vd : ‖deriv f r‖*r ≤ C*(r+1)^(5-d₀) :=
    (mul_le_mul_of_nonneg_left (by linarith : r ≤ r+1) (norm_nonneg _)).trans v
  have wd : ‖deriv (deriv f) r‖ * r ≤ C*(r+1)^(5-d₀) :=
    (le_mul_of_one_le_right (by positivity) (by linarith : 1 ≤ r+1)).trans w
  have h0 : 0 < C*(r+1)^(5-d₀) := by positivity
  rw [show -(d₀-5) = 5-d₀ by ring, (hjet r hr).2, (hjet r hr).1]
  refine ⟨?_,?_,?_⟩
  · rw [euler, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr]
    nlinarith only [vd,h0]
  · refine (mul_le_mul_of_nonneg_right (norm_add_le _ _) (by positivity : 0 ≤ r+1)).trans ?_
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr]
    nlinarith only [v,w,h0]
  · refine (mul_le_mul_of_nonneg_right (norm_add_le _ _) hr.le).trans ?_
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr]
    norm_num
    nlinarith only [wd,z]

theorem after_subtraction {f : ℝ → ℂ} {q C : ℝ} {k : ℕ}
    (hf : OscSymbol f (2*q+5/2+2*k) C) (hC : 0 < C)
    (hk : 3/2 < q+k) : Endpoint f :=
  endpoint_of_osc hf (by linarith) hC

theorem one_term_sufficient {f : ℝ → ℂ} {q C ν : ℝ}
    (hf : OscSymbol f (2*q+5/2+2) C) (hC : 0 < C)
    (hν : 1 < ν) (hq : ν/2 ≤ q) : Endpoint f :=
  endpoint_of_osc hf (by linarith) hC


/-- A finite power of log at the far endpoint is harmless. -/
structure LogOscSymbol (f : ℝ → ℂ) (d₀ C : ℝ) (L : ℕ) extends Regular f where
  ddd : ∀ r : ℝ, 0 < r → DifferentiableAt ℝ (deriv (deriv f)) r
  c3 : ContinuousOn (deriv (deriv (deriv f))) (Ioi 0)
  estimates : ∀ r : ℝ, 0 < r →
    ‖f r‖ ≤ C*(r+1)^(-d₀)*(1+Real.log (r+1))^L ∧
    ‖deriv f r‖ ≤ C*(r+1)^(1-d₀)*(1+Real.log (r+1))^L ∧
    ‖deriv (deriv f) r‖ * r ≤ C*(r+1)^(3-d₀)*(1+Real.log (r+1))^L ∧
    ‖deriv (deriv (deriv f)) r‖ * r^2 ≤ C*(r+1)^(5-d₀)*(1+Real.log (r+1))^L

theorem endpoint_of_log {f : ℝ → ℂ} {d₀ C : ℝ} {L : ℕ}
    (hf : LogOscSymbol f d₀ C L) (hd : 11/2 < d₀) (hC : 0 < C) : Endpoint f := by
  let ε := (d₀ - 11/2)/2
  obtain ⟨D,hD,hlog⟩ := Item35.absorb_log L ε (by unfold ε; linarith)
  apply endpoint_of_osc (d₀ := d₀-ε) (C := C*D) _ (by unfold ε; linarith) (by positivity)
  refine ⟨hf.toRegular, hf.ddd, hf.c3, ?_⟩
  intro r hr
  have he (a b : ℝ) (hab : b = a+ε) :
      C*(r+1)^a*(1+Real.log (r+1))^L ≤ C*D*(r+1)^b := by
    refine (mul_le_mul_of_nonneg_left (hlog (r+1) (by linarith)) (by positivity : 0 ≤ C*(r+1)^a)).trans ?_
    rw [hab, Real.rpow_add (by linarith : 0 < r+1)]
    exact le_of_eq (by ring)
  obtain ⟨u,v,w,z⟩ := hf.estimates r hr
  exact ⟨u.trans (he _ _ (by ring)),v.trans (he _ _ (by ring)),
    w.trans (he _ _ (by ring)),z.trans (he _ _ (by ring))⟩

/-- Under differentiated asymptotics for the actual remainder after stripping
one oscillatory row, the allowed rate range supplies the required strict margin.
The separated row itself still has to be included in the outer construction. -/
theorem one_term_log {f : ℝ → ℂ} {q C ν : ℝ} {L : ℕ}
    (hf : LogOscSymbol f (2*q+5/2+2) C L) (hC : 0 < C)
    (hν : 1 < ν) (hq : ν/2 ≤ q) : Endpoint f :=
  endpoint_of_log hf (by linarith) hC

theorem one_term_to_filtration {f : ℝ → ℂ} {q C ν : ℝ} {L : ℕ}
    (hf : LogOscSymbol f (2*q+5/2+2) C L) (hC : 0 < C)
    (hν : 1 < ν) (hq : ν/2 ≤ q) :
    ∃ A : ℝ, 0 < A ∧ ∀ s : ℝ, 1 ≤ s → ∀ j : ℕ, j ≤ 1 →
      (∀ r : ℝ, 0 < r → DifferentiableAt ℝ (jet f q ν j s) r ∧
        DifferentiableAt ℝ (deriv (jet f q ν j s)) r) ∧
      radial (jet f q ν j s) ∧
      Item35.xNorm (jet f q ν j s) ≤ A * s ^ (-(q/(2*ν))) :=
  for_filtration hν (by linarith) (one_term_log hf hC hν hq)

#print axioms endpoint_of_osc
#print axioms after_subtraction
#print axioms one_term_sufficient
#print axioms endpoint_of_log
#print axioms one_term_log
#print axioms one_term_to_filtration
end HBL.V7.Item36
