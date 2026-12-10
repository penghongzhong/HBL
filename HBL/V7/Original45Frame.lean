module
public import HBL.V7.Original47PhysicalReturn
import all HBL.V7.Original35Corrected

/-! Fixed-radius Euler differentiation for a profile on a moving scale.
The two spatial energies are computed before any finite summation. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped Topology
namespace HBL.V7.Item45
open Item35 Item36 Item40

abbrev Field := ℝ → ℝ → ℂ
abbrev Shape := ℝ × ℝ → ℂ

def scaled (K d α : ℝ) (P : Shape) (s r : ℝ) : ℂ :=
  (((K*s)^(-d) : ℝ) : ℂ) * P (s,(K*s)^(-α)*r)

def transported (d α : ℝ) (P : Shape) (j : ℕ) (s y : ℝ) :=
  if j = 0 then P (s,y) else
    -(d : ℂ) * P (s,y) + fderiv ℝ P (s,y) (s,-α*y)

private theorem power {s K : ℝ} (hs : 0 < s) (hk : 0 < K) (p : ℝ) :
    HasDerivAt (fun t : ℝ => (K*t)^(-p)) (-p*(K*s)^(-p)/s) s := by
  have hx : 0 < K*s := by positivity
  convert ((hasDerivAt_id' s).const_mul K).rpow_const (p := -p) (.inl hx.ne') using 1
  rw [Real.rpow_sub_one hx.ne']
  field_simp

theorem transport {s K r d α : ℝ} {P : Shape} (hs : 0 < s) (hk : 0 < K)
    (hP : DifferentiableAt ℝ P (s,(K*s)^(-α)*r)) :
    DifferentiableAt ℝ (fun t => scaled K d α P t r) s ∧
    ∀ j : ℕ, timeJet (scaled K d α P) j s r =
      dilate (transported d α P j s) ((K*s)^(-d)) ((K*s)^(-α)) r := by
  have ht := (hasDerivAt_id' s).prodMk ((power hs hk α).mul_const r)
  have h := (power hs hk d).ofReal_comp.fun_mul (hP.hasFDerivAt.comp_hasDerivAt s ht)
  refine ⟨h.differentiableAt,fun j => ?_⟩
  by_cases hj : j = 0
  · simp [timeJet,transported,scaled,dilate,hj]
  rw [timeJet,ite_eq_right hj,show deriv (fun t => scaled K d α P t r) s = _ from h.deriv,
    dilate,transported,ite_eq_right hj]
  have he : (s,-α*((K*s)^(-α)*r)) = s • ((1:ℝ),-α*(K*s)^(-α)/s*r) := by
    ext <;> simp
    field_simp
  rw [he,ContinuousLinearMap.map_smul,Complex.real_smul]
  simp only [Function.comp_apply,Complex.ofReal_div,Complex.ofReal_mul,Complex.ofReal_neg]
  have hsC : (s:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs.ne'
  field_simp [hsC]

theorem localize {f g : ℝ → ℂ} (h : EqOn f g (Ioi 0)) (hg : valid g) :
    valid f ∧ xNorm f = xNorm g := by
  have e (x : ℝ) (hx : 0 < x) : f =ᶠ[𝓝 x] g := h.eventuallyEq_of_mem (Ioi_mem_nhds hx)
  have he (m : ℕ) : EqOn (density f m) (density g m) (Ioi 0) := by
    intro r hr
    rw [density,density,(e r hr).deriv.deriv_eq,(e r hr).deriv_eq]
  exact ⟨⟨fun x hx => ⟨(hg.1 x hx).1.congr_of_eventuallyEq (e x hx),
      (hg.1 x hx).2.congr_of_eventuallyEq (e x hx).deriv⟩,
      fun m hm => (hg.2 m hm).congr_fun (he m).symm measurableSet_Ioi⟩,
    by unfold xNorm energy
       rw [setIntegral_congr_fun measurableSet_Ioi (he 1),
           setIntegral_congr_fun measurableSet_Ioi (he 2)]⟩

theorem uniform_energy {f : ℝ → ℂ} {p C : ℝ} (hp : 1/2 < p) (hf : Symbol f p C)
    (m : ℕ) (hm : m = 1 ∨ m = 2) :
    energy f m ≤ ∫ r in Ioi (0:ℝ), 2*C^2 * (r+1)^(-p + -p) := by
  have hi := integrableOn_add_rpow_Ioi_of_lt (a := -p + -p) (m := 1) (c := 0)
    (by linarith) (by norm_num)
  apply integral_mono_ae (of_symbol hp hf m hm) (hi.const_mul (2*C^2))
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
  have h : 0 < r := hr
  obtain ⟨_, h1,h2⟩ := hf.bound r h
  have h3 : ‖deriv f r‖ * r ≤ C * (r+1)^(-p) := by nlinarith [norm_nonneg (deriv f r)]
  have h4 : ‖deriv f r‖ ≤ C * (r+1)^(-p) := by nlinarith [norm_nonneg (deriv f r)]
  rw [Real.rpow_add (by positivity : 0 < r+1)]
  unfold density
  split
  · nlinarith only [pow_le_pow_left₀ (by positivity) h3 2,sq_nonneg (C * (r+1)^(-p))]
  · nlinarith only [pow_le_pow_left₀ (by positivity) h2 2,pow_le_pow_left₀ (norm_nonneg _) h4 2]

/-- At scale x^α, a pointwise amplitude x^(-d) costs exactly x^(α/2)
in the first derivative norm, and gains x^(-α/2) in the second. -/
theorem scale_pair {f : ℝ → ℂ} {x d α : ℝ} (hx : 1 ≤ x) (hf : valid f) :
    let u := dilate f (x^(-d)) (x^(-α))
    valid u ∧ hNorm u 1 = x^(-d+α/2)*hNorm f 1 ∧
    hNorm u 2 = x^(-d-α/2)*hNorm f 2 := by
  have hx' : 0 < x := by linarith
  have hr : Regular f := ⟨fun y h => (hf.1 y h).1,fun y h => (hf.1 y h).2⟩
  have hd := dilation_energy hr hf.2 (Real.rpow_pos_of_pos hx' (-d))
    (Real.rpow_pos_of_pos hx' (-α))
  have hu := (dilation_derivs (a := x^(-d)) hr (Real.rpow_pos_of_pos hx' (-α))).1
  refine ⟨⟨fun y h => ⟨hu.d y h,hu.dd y h⟩,fun m hm => (hd m hm).1⟩,?_,?_⟩
  · have ee : (x ^ (-d))^2 / x^(-α) = (x^(-d+α/2))^2 := by
      simp only [sq,← Real.rpow_add hx',← Real.rpow_sub hx']
      congr 1
      ring
    unfold hNorm
    rw [(hd 1 (.inl rfl)).2,ite_eq_left rfl,ee,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (by positivity)]
  · have ee : (x ^ (-d))^2 * x^(-α) = (x^(-d-α/2))^2 := by
      simp only [sq,← Real.rpow_add hx']
      congr 1
      ring
    unfold hNorm
    rw [(hd 2 (.inr rfl)).2,ite_eq_right (by decide : (2:ℕ) ≠ 1),ee,
      Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (by positivity)]

/-- Conditions on the functions before pulling back. No time or spatial
estimate of the pulled-back error is included. -/
structure Rows (d α : ℝ) (P : Shape) : Prop where
  diff : ∀ s : ℝ, 1 ≤ s → ∀ y : ℝ, 0 < y → DifferentiableAt ℝ P (s,y)
  finite : ∃ B : ℝ, 0 < B ∧ ∀ s : ℝ, 1 ≤ s → ∀ j : ℕ, j ≤ 1 →
    valid (transported d α P j s) ∧
      ∀ m : ℕ, m = 1 ∨ m = 2 → hNorm (transported d α P j s) m ≤ B

structure Envelopes (d α : ℝ) (P : Shape) : Prop where
  diff : ∀ s : ℝ, 1 ≤ s → ∀ y : ℝ, 0 < y → DifferentiableAt ℝ P (s,y)
  bound : ∃ p C : ℝ, 1/2 < p ∧ 0 < C ∧ ∀ s : ℝ, 1 ≤ s → ∀ j : ℕ, j ≤ 1 →
    Symbol (transported d α P j s) p C

theorem Envelopes.rows {d α : ℝ} {P : Shape} (h : Envelopes d α P) : Rows d α P := by
  obtain ⟨p,C,hp,_,hb⟩ := h.bound
  let U := ∫ r in Ioi (0:ℝ), 2*C^2 * (r+1)^(-p + -p)
  refine ⟨h.diff,1+Real.sqrt U, by positivity,fun s hs j hj => ?_⟩
  have hw := hb s hs j hj
  refine ⟨⟨fun y hy => ⟨hw.d y hy,hw.dd y hy⟩, of_symbol hp hw⟩,fun m hm => ?_⟩
  exact (Real.sqrt_le_sqrt (uniform_energy hp hw m hm)).trans (le_add_of_nonneg_left zero_le_one)

/-- A bound in the two original radial energies, including the actual
fixed-R time derivative. -/
theorem scaled_control {K d α A : ℝ} {P : Shape} (hk : 1 ≤ K)
    (ha : 0 ≤ α) (hA : 0 ≤ A) (hd : A ≤ d-α/2) (h : Rows d α P) :
    controlled (scaled K d α P) (-A) := by
  have kp : 0 < K := by linarith
  have hh (s : ℝ) (hs : 1 ≤ s) (r : ℝ) (hr : 0 < r) :=
    transport (r := r) (d := d) (α := α) (show 0 < s by linarith) kp
      (h.diff s hs _ (by have : 0 < s := by linarith
                         positivity))
  obtain ⟨B,hb,hf⟩ := h.finite
  refine ⟨fun s hs r hr => (hh s hs r hr).1,B+B,by positivity,?_⟩
  intro s hs j hj
  have sp : 0 < s := by linarith
  have sx : s ≤ K*s := le_mul_of_one_le_left sp.le hk
  have hx : 1 ≤ K*s := hs.trans sx
  obtain ⟨hv,hm⟩ := hf s hs j hj
  obtain ⟨hu,h₁,h₂⟩ := scale_pair (d := d) (α := α) hx hv
  obtain ⟨hw,he⟩ := localize (f := timeJet (scaled K d α P) j s)
    (fun r hr => (hh s hs r hr).2 j) hu
  refine ⟨hw,he.le.trans ((xNorm_add _).trans ?_)⟩
  have hle (p : ℝ) (hp : p ≤ -A) : (K*s)^p ≤ s^(-A) :=
    (Real.rpow_le_rpow_of_exponent_le hx hp).trans
      (Real.rpow_le_rpow_of_nonpos sp sx (neg_nonpos.mpr hA))
  rw [h₁,h₂,add_mul,mul_comm B]
  exact add_le_add
    (mul_le_mul (hle _ (by linarith)) (hm 1 (.inl rfl)) (Real.sqrt_nonneg _) (by positivity))
    (mul_le_mul (hle _ (by linarith)) (hm 2 (.inr rfl)) (Real.sqrt_nonneg _) (by positivity))

#print axioms Envelopes.rows
#print axioms scaled_control
#print axioms transport
#print axioms uniform_energy
#print axioms scale_pair
end HBL.V7.Item45

