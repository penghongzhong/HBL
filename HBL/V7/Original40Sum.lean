module
public import HBL.V7.Original40Stages
import all HBL.V7.Original35Corrected
public import Mathlib.Analysis.Calculus.FDeriv.Measurable

/-!
Finite sums in the exact radial norm of Item 35, including the actual
Euler derivative in time. All differentiability on the radius is local
to (0,∞). No norm or regularity of a sum is assumed.
-/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped Topology
namespace HBL.V7.Item40
open Item35

def valid (f : ℝ → ℂ) : Prop :=
  (∀ r : ℝ, 0 < r → DifferentiableAt ℝ f r ∧ DifferentiableAt ℝ (deriv f) r) ∧
  (∀ m : ℕ, m = 1 ∨ m = 2 → IntegrableOn (density f m) (Ioi 0))

def timeJet (F : ℝ → ℝ → ℂ) (j : ℕ) (s r : ℝ) : ℂ :=
  if j = 0 then F s r else (s : ℂ) * deriv (fun t => F t r) s

def controlled (F : ℝ → ℝ → ℂ) (d : ℝ) : Prop :=
  (∀ s : ℝ, 1 ≤ s → ∀ r : ℝ, 0 < r → DifferentiableAt ℝ (fun t => F t r) s) ∧
  ∃ C : ℝ, 0 < C ∧ ∀ s : ℝ, 1 ≤ s → ∀ j : ℕ, j ≤ 1 →
    valid (timeJet F j s) ∧ xNorm (timeJet F j s) ≤ C * s ^ d

private theorem dens_nonneg (f : ℝ → ℂ) (m : ℕ) (r : ℝ) : 0 ≤ density f m r := by
  unfold density
  split <;> positivity

private theorem component (a b c : ℂ) (r : ℝ) (hr : 0 ≤ r) (hc : c = a+b) :
    (‖c‖*r)^2 ≤ 2*((‖a‖*r)^2 + (‖b‖*r)^2) := by
  subst c
  have h := mul_le_mul_of_nonneg_right (norm_add_le a b) hr
  rw [add_mul] at h
  apply le_trans (pow_le_pow_left₀ (by positivity) h 2)
  nlinarith [sq_nonneg (‖a‖ * r - ‖b‖ * r)]

theorem valid_add {f g h : ℝ → ℂ}
    (hf : valid f) (hg : valid g) (he : ∀ r : ℝ, 0 < r → h r = f r + g r) :
    valid h ∧ xNorm h ≤ 2*(xNorm f + xNorm g) := by
  have e (r : ℝ) (hr : 0 < r) : h =ᶠ[𝓝 r] f + g :=
    eventually_of_mem (lt_mem_nhds hr) fun t ht => he t ht
  have e1 (r : ℝ) (hr : 0 < r) : deriv h r = deriv f r + deriv g r :=
    (e r hr).deriv_eq.trans (deriv_add (hf.1 r hr).1 (hg.1 r hr).1)
  have e' (r : ℝ) (hr : 0 < r) : deriv h =ᶠ[𝓝 r] deriv f + deriv g :=
    eventually_of_mem (lt_mem_nhds hr) fun t ht => e1 t ht
  have e2 (r : ℝ) (hr : 0 < r) :
      deriv (deriv h) r = deriv (deriv f) r + deriv (deriv g) r :=
    (e' r hr).deriv_eq.trans (deriv_add (hf.1 r hr).2 (hg.1 r hr).2)
  have cmp (m : ℕ) (r : ℝ) (hr : 0 < r) :
      density h m r ≤ 2 * (density f m r + density g m r) := by
    have h1 := component _ _ _ r hr.le (e1 r hr)
    have h2 := component _ _ _ r hr.le (e2 r hr)
    have h3 := component _ _ _ 1 zero_le_one (e1 r hr)
    simp only [mul_one] at h3
    unfold density
    split
    · exact h1
    · linarith
  have E (m : ℕ) (hm : m = 1 ∨ m = 2) :
      IntegrableOn (density h m) (Ioi 0) ∧
      energy h m ≤ 2 * (energy f m + energy g m) := by
    have ia := hf.2 m hm
    have ib := hg.2 m hm
    have ic := (ia.add ib).const_mul (2:ℝ)
    have hd : Measurable (density h m) := by
      unfold density
      by_cases hm' : m = 1
      · simp only [hm', ite_true]
        exact ((measurable_deriv h).norm.mul measurable_id).pow_const _
      · simp only [ite_eq_right hm']
        exact (((measurable_deriv (deriv h)).norm.mul measurable_id).pow_const _).add
          ((measurable_deriv h).norm.pow_const _)
    have hae : ∀ᵐ r ∂volume.restrict (Ioi (0:ℝ)),
        density h m r ≤ 2 * (density f m r + density g m r) :=
      (ae_restrict_mem measurableSet_Ioi).mono (fun r hr => cmp m r hr)
    have hi : IntegrableOn (density h m) (Ioi 0) := by
      refine Integrable.mono' ic hd.aestronglyMeasurable ?_
      filter_upwards [hae] with r hr
      rwa [Real.norm_of_nonneg (dens_nonneg h m r)]
    refine ⟨hi, ?_⟩
    unfold energy
    rw [← integral_add ia ib, ← integral_const_mul]
    exact integral_mono_ae hi ic hae
  refine ⟨⟨fun r hr => ⟨(((hf.1 r hr).1.add (hg.1 r hr).1).congr_of_eventuallyEq
      (e r hr)), (((hf.1 r hr).2.add (hg.1 r hr).2).congr_of_eventuallyEq
      (e' r hr))⟩,fun m hm => (E m hm).1⟩, ?_⟩
  have hn (u : ℝ → ℂ) (m : ℕ) : 0 ≤ energy u m := integral_nonneg (dens_nonneg u m)
  have sq (u : ℝ → ℂ) : xNorm u ^2 = energy u 1 + energy u 2 :=
    Real.sq_sqrt (add_nonneg (hn u 1) (hn u 2))
  have np (u : ℝ → ℂ) : 0 ≤ xNorm u := Real.sqrt_nonneg _
  apply le_of_sq_le_sq _ (by exact mul_nonneg (by norm_num) (add_nonneg (np _) (np _)))
  nlinarith [sq h,sq f,sq g,(E 1 (.inl rfl)).2,(E 2 (.inr rfl)).2,
    sq_nonneg (xNorm f),sq_nonneg (xNorm g),mul_nonneg (np f) (np g)]

theorem controlled_add {F G : ℝ → ℝ → ℂ} {d : ℝ}
    (hf : controlled F d) (hg : controlled G d) : controlled (F+G) d := by
  obtain ⟨tf,C,hC,hF⟩ := hf
  obtain ⟨tg,D,hD,hG⟩ := hg
  refine ⟨fun s hs r hr => (tf s hs r hr).add (tg s hs r hr), 2*(C+D),by positivity,?_⟩
  intro s hs j hj
  have he (r : ℝ) (hr : 0 < r) :
      timeJet (F+G) j s r = timeJet F j s r + timeJet G j s r := by
    unfold timeJet
    split
    · rfl
    · simp only [Pi.add_apply,deriv_fun_add (tf s hs r hr) (tg s hs r hr),mul_add]
  have hb := valid_add (hF s hs j hj).1 (hG s hs j hj).1 he
  refine ⟨hb.1,hb.2.trans ?_⟩
  linarith [(hF s hs j hj).2,(hG s hs j hj).2]

theorem controlled_sum {X : Type*} (t : Finset X) (F : X → ℝ → ℝ → ℂ)
    {d : ℝ} (h : ∀ x ∈ t, controlled (F x) d) : controlled (∑ x ∈ t, F x) d := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    refine ⟨fun s _ r _ => differentiableAt_const _, 1,one_pos,?_⟩
    intro s hs j _
    have he : timeJet 0 j s = 0 := by
      funext r
      simp [timeJet]
    rw [he]
    have hz : ∀ m, density 0 m = 0 := by
      intro m
      funext r
      simp [density]
    refine ⟨⟨by simp,fun m _ => by rw [hz]; exact integrable_zero _ _ _⟩,?_⟩
    simp only [xNorm, energy, hz, Pi.zero_apply, integral_zero, add_zero, Real.sqrt_zero, one_mul]
    exact Real.rpow_nonneg (zero_le_one.trans hs) _
  | @insert x t hx ih =>
    rw [Finset.sum_insert hx]
    exact controlled_add (h x (Finset.mem_insert_self _ _))
      (ih fun y hy => h y (Finset.mem_insert_of_mem hy))

theorem inner_control (χ P : ℝ → ℂ) (ρ μ : ℝ) (a L : ℕ)
    (hχ : ContDiff ℝ 3 χ) (hz : ∀ x : ℝ, 2 < x → χ x = 0)
    (hP : ∃ C : ℝ, 0 < C ∧ SymbolBound P μ L C)
    {A ε : ℝ} (ho : A ≤ order ρ (1/4) μ) (hε : 0 < ε) :
    controlled (profile χ P ρ (1/4) a) (-A+ε) := by
  obtain ⟨⟨_,_,hi⟩,hr,_⟩ := original35_corrected χ P ρ (1/4) μ a L
    (by norm_num) (by norm_num) hχ hz hP
  obtain ⟨D,hD,h⟩ := hr ε hε
  refine ⟨?_,D,hD,?_⟩
  · intro s hs r _
    have hp : 0 < s := by linarith
    have hdχ : Differentiable ℝ χ := hχ.differentiable (by norm_num)
    have hd := ((hasDerivAt_id' s).rpow_const (p := -ρ) (Or.inl hp.ne')).fun_mul
      ((Real.hasDerivAt_log hp.ne').fun_pow a)
    have hc := (hdχ (r/s^(1/4:ℝ))).hasDerivAt.scomp s ((hasDerivAt_const s r).fun_div
      ((hasDerivAt_id' s).rpow_const (p := (1/4:ℝ)) (Or.inl hp.ne'))
      (Real.rpow_pos_of_pos hp _).ne')
    exact ((hd.ofReal_comp.fun_mul hc).mul_const (P r)).differentiableAt
  · intro s hs j hj
    obtain ⟨_,_,ht⟩ := temporal χ ρ (1/4) a hχ hz
    obtain ⟨ψ,hψ,he⟩ := ht s hs j hj
    obtain ⟨_,_,hp⟩ := hP
    change valid (jet χ P ρ (1/4) a j s) ∧ _
    refine ⟨⟨?_,fun m hm => (hi s hs j hj m hm).1⟩,(h s hs j hj).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hs (by linarith)) hD.le)⟩
    rw [he]
    have hcd : ContDiff ℝ 2 (piece ψ P (s^(1/4:ℝ))) :=
      (hψ.1.comp (contDiff_id.div_const _)).mul hp.1
    exact fun r _ => ⟨hcd.differentiable (by norm_num) r,hcd.differentiable_deriv_two r⟩

#print axioms valid_add
#print axioms controlled_sum
#print axioms inner_control

end HBL.V7.Item40
