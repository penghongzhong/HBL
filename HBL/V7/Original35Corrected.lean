module
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Convert

public section

noncomputable section
open MeasureTheory Set
open scoped ContDiff
namespace HBL.V7.Item35
def weight (p : ℝ) (L : ℕ) (r : ℝ) : ℝ :=
  (1+r) ^ p * (1+Real.log (1+r)) ^ L
def SymbolBound (P : ℝ → ℂ) (μ : ℝ) (L : ℕ) (C : ℝ) : Prop :=
  ContDiff ℝ 2 P ∧ ∀ r : ℝ, 0 ≤ r →
    ‖P r‖ ≤ C * weight μ L r ∧
    ‖deriv P r‖ ≤ C * weight (μ-1) L r ∧
    ‖deriv (deriv P) r‖ ≤ C * weight (μ-2) L r
def CutBound (χ : ℝ → ℂ) (B : ℝ) : Prop :=
  ContDiff ℝ 2 χ ∧ (∀ x : ℝ, 2 < x → χ x = 0) ∧
  ∀ x : ℝ, 0 ≤ x → ‖χ x‖ ≤ B ∧ ‖deriv χ x‖ ≤ B ∧ ‖deriv (deriv χ) x‖ ≤ B
def piece (χ P : ℝ → ℂ) (S r : ℝ) : ℂ := χ (r/S) * P r
def amp (ρ : ℝ) (a : ℕ) (s : ℝ) : ℝ := s ^ (-ρ) * (1+Real.log s) ^ a
def profile (χ P : ℝ → ℂ) (ρ θ : ℝ) (a : ℕ) (s r : ℝ) : ℂ :=
  ((s ^ (-ρ) * (Real.log s) ^ a : ℝ) : ℂ) * χ (r / s ^ θ) * P r
def jet (χ P : ℝ → ℂ) (ρ θ : ℝ) (a j : ℕ) (s r : ℝ) : ℂ :=
  if j = 0 then profile χ P ρ θ a s r
  else (s : ℂ) * deriv (fun t => profile χ P ρ θ a t r) s
end HBL.V7.Item35
end

/-!
Spatial part of item 35. On 0 ≤ r ≤ 2S and S ≥ 1, each scale factor S⁻¹
can pay for one order of decay of the actual symbol at r. This works with
either sign of the real exponent and keeps the interior weight intact.
-/

noncomputable section
open Set Filter
open scoped Topology ContDiff

namespace HBL.V7.Item35

private theorem weight_nn (p : ℝ) (L : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    0 ≤ weight p L r := by
  have h : 0 ≤ Real.log (1+r) := Real.log_nonneg (by linarith)
  unfold weight
  positivity

private theorem absorb_scale (p : ℝ) (L : ℕ) {r S : ℝ}
    (hr : 0 ≤ r) (hS : 1 ≤ S) (hs : r ≤ 2*S) :
    S⁻¹ * weight p L r ≤ 3 * weight (p-1) L r := by
  have hr' : 0 < 1 + r := by linarith
  have hS' : 0 < S := by linarith
  have hrat : S⁻¹ * (1+r) ≤ 3 := (inv_mul_le_iff₀ hS').2 (by linarith)
  have hwt : weight p L r = (1+r) * weight (p-1) L r := by
    unfold weight
    rw [Real.rpow_sub hr', Real.rpow_one]
    field_simp [hr'.ne']
  rw [hwt, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right hrat (weight_nn _ L hr)

private theorem scaled_jets (χ : ℝ → ℂ) (S : ℝ) (hχ : ContDiff ℝ 2 χ) (r : ℝ) :
    deriv (fun t : ℝ => χ (t/S)) r = (S : ℂ)⁻¹ * deriv χ (r/S) ∧
    deriv (deriv (fun t : ℝ => χ (t/S))) r =
      (S : ℂ)⁻¹ * ((S : ℂ)⁻¹ * deriv (deriv χ) (r/S)) := by
  have hfirst (t : ℝ) : HasDerivAt (fun y : ℝ => χ (y/S))
      ((S : ℂ)⁻¹ * deriv χ (t/S)) t := by
    have h := (hχ.differentiable (by norm_num) (t/S)).hasDerivAt
    simpa only [Function.comp_def, id_eq, one_div, Complex.real_smul, Complex.ofReal_inv]
      using h.scomp t ((hasDerivAt_id t).div_const S)
  refine ⟨(hfirst r).deriv, ?_⟩
  have he : deriv (fun y : ℝ => χ (y/S)) = fun t => (S : ℂ)⁻¹ * deriv χ (t/S) :=
    funext fun t => (hfirst t).deriv
  rw [he]
  have h := (hχ.differentiable_deriv_two (r/S)).hasDerivAt
  simpa only [Function.comp_def, id_eq, one_div, Complex.real_smul, Complex.ofReal_inv]
    using ((h.scomp r ((hasDerivAt_id r).div_const S)).const_mul (S : ℂ)⁻¹).deriv

private theorem exterior_jets (χ P : ℝ → ℂ) (B S : ℝ) (hχ : CutBound χ B)
    (hS : 1 ≤ S) (r : ℝ) (hr : 2*S < r) :
    piece χ P S r = 0 ∧ deriv (piece χ P S) r = 0 ∧
    deriv (deriv (piece χ P S)) r = 0 := by
  have hS' : 0 < S := by linarith
  have he : piece χ P S =ᶠ[𝓝 r] (fun _ => 0) := by
    filter_upwards [Ioi_mem_nhds hr] with t ht
    rw [piece, hχ.2.1 _ ((lt_div_iff₀ hS').2 ht), zero_mul]
  refine ⟨he.eq_of_nhds, ?_, ?_⟩
  · rw [he.deriv_eq, deriv_const]
  · rw [he.deriv.deriv_eq]
    simp

/-- Uniform two-derivative estimates for the actual scaled product,
including the vanishing of both derivatives outside its support. -/
theorem spatial (χ P : ℝ → ℂ) (μ : ℝ) (L : ℕ) (C B S : ℝ)
    (hP : SymbolBound P μ L C) (hχ : CutBound χ B)
    (hC : 0 ≤ C) (hB : 0 ≤ B) (hS : 1 ≤ S) :
    SymbolBound (piece χ P S) μ L (20 * B * C) ∧
    ∀ r : ℝ, 2*S < r → deriv (piece χ P S) r = 0 ∧
      deriv (deriv (piece χ P S)) r = 0 := by
  let H := fun r : ℝ => χ (r/S)
  have hH : ContDiff ℝ 2 H := hχ.1.comp (contDiff_id.div_const S)
  have hS' : 0 < S := by linarith
  have hBC : 0 ≤ B*C := mul_nonneg hB hC
  refine ⟨⟨hH.mul hP.1, ?_⟩, fun r hr => (exterior_jets χ P B S hχ hS r hr).2⟩
  intro r hr
  have h₀ := weight_nn μ L hr
  have h₁ := weight_nn (μ-1) L hr
  have h₂ := weight_nn (μ-2) L hr
  by_cases hs : 2*S < r
  · obtain ⟨he, he', he''⟩ := exterior_jets χ P B S hχ hS r hs
    rw [he, he', he'', norm_zero]
    exact ⟨by positivity, by positivity, by positivity⟩
  have hs' : r ≤ 2*S := not_lt.mp hs
  have hu := absorb_scale μ L hr hS hs'
  have hv : S⁻¹ * weight (μ-1) L r ≤ 3 * weight (μ-2) L r := by
    convert absorb_scale (μ-1) L hr hS hs' using 2
    congr 1
    ring
  have hw : S⁻¹ * (S⁻¹ * weight μ L r) ≤ 9 * weight (μ-2) L r := by
    calc
      _ ≤ S⁻¹ * (3 * weight (μ-1) L r) :=
        mul_le_mul_of_nonneg_left hu (inv_nonneg.mpr hS'.le)
      _ = 3 * (S⁻¹ * weight (μ-1) L r) := by ring
      _ ≤ 3 * (3 * weight (μ-2) L r) := mul_le_mul_of_nonneg_left hv (by norm_num)
      _ = _ := by ring
  obtain ⟨hp, hp', hp''⟩ := hP.2 r hr
  obtain ⟨hc, hc', hc''⟩ := hχ.2.2 (r/S) (div_nonneg hr hS'.le)
  have hb : ‖H r‖ ≤ B := hc
  have hb' : ‖deriv H r‖ ≤ S⁻¹ * B := by
    rw [show deriv H r = _ from (scaled_jets χ S hχ.1 r).1,
      norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hS']
    exact mul_le_mul_of_nonneg_left hc' (inv_nonneg.mpr hS'.le)
  have hb'' : ‖deriv (deriv H) r‖ ≤ S⁻¹ * (S⁻¹ * B) := by
    rw [show deriv (deriv H) r = _ from (scaled_jets χ S hχ.1 r).2, norm_mul, norm_mul,
      norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hS']
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hc'' (by positivity)) (by positivity)
  have hH₁ (t : ℝ) := (hH.differentiable (by norm_num) t).hasDerivAt
  have hP₁ (t : ℝ) := (hP.1.differentiable (by norm_num) t).hasDerivAt
  have hH₂ := (hH.differentiable_deriv_two r).hasDerivAt
  have hP₂ := (hP.1.differentiable_deriv_two r).hasDerivAt
  have he : deriv (piece χ P S) =
      fun t => deriv H t * P t + H t * deriv P t :=
    funext fun t => ((hH₁ t).mul (hP₁ t)).deriv
  have he' : deriv (deriv (piece χ P S)) r =
      (deriv (deriv H) r * P r + deriv H r * deriv P r) +
      (deriv H r * deriv P r + H r * deriv (deriv P) r) := by
    rw [he]
    exact ((hH₂.mul (hP₁ r)).add ((hH₁ r).mul hP₂)).deriv
  have hterm : ‖deriv H r * P r‖ ≤ 3 * B*C * weight (μ-1) L r := by
    rw [norm_mul]
    calc
      _ ≤ (S⁻¹ * B) * (C * weight μ L r) :=
        mul_le_mul hb' hp (norm_nonneg _) (by positivity)
      _ = B*C * (S⁻¹ * weight μ L r) := by ring
      _ ≤ B*C * (3 * weight (μ-1) L r) := mul_le_mul_of_nonneg_left hu hBC
      _ = _ := by ring
  have hmix : ‖deriv H r * deriv P r‖ ≤ 3 * B*C * weight (μ-2) L r := by
    rw [norm_mul]
    calc
      _ ≤ (S⁻¹ * B) * (C * weight (μ-1) L r) :=
        mul_le_mul hb' hp' (norm_nonneg _) (by positivity)
      _ = B*C * (S⁻¹ * weight (μ-1) L r) := by ring
      _ ≤ B*C * (3 * weight (μ-2) L r) := mul_le_mul_of_nonneg_left hv hBC
      _ = _ := by ring
  have hhigh : ‖deriv (deriv H) r * P r‖ ≤ 9 * B*C * weight (μ-2) L r := by
    rw [norm_mul]
    calc
      _ ≤ S⁻¹ * (S⁻¹ * B) * (C * weight μ L r) :=
        mul_le_mul hb'' hp (norm_nonneg _) (by positivity)
      _ = B*C * (S⁻¹ * (S⁻¹ * weight μ L r)) := by ring
      _ ≤ B*C * (9 * weight (μ-2) L r) := mul_le_mul_of_nonneg_left hw hBC
      _ = _ := by ring
  refine ⟨?_, ?_, ?_⟩
  · change ‖H r * P r‖ ≤ _
    rw [norm_mul]
    apply (mul_le_mul hb hp (norm_nonneg _) hB).trans
    nlinarith [mul_nonneg hBC h₀]
  · rw [he]
    apply (norm_add_le _ _).trans
    have hlast := mul_le_mul hb hp' (norm_nonneg _) hB
    rw [norm_mul (H r)]
    nlinarith [mul_nonneg hBC h₁]
  · rw [he']
    apply (norm_add_le _ _).trans
    apply (add_le_add (norm_add_le _ _) (norm_add_le _ _)).trans
    have hlast := mul_le_mul hb hp'' (norm_nonneg _) hB
    rw [norm_mul (H r)]
    nlinarith [mul_nonneg hBC h₂]

end HBL.V7.Item35
end

/-! The two time jets of the inner symbol in prescribed-rate v7, item 35.
Both jets have a cutoff whose first two spatial derivatives are controlled
by the same power-log envelope, uniformly in the scale. -/

noncomputable section
open Set Filter
open scoped ContDiff Topology
namespace HBL.V7.Item35

def eulerCut (χ : ℝ → ℂ) (x : ℝ) : ℂ := (x : ℂ) * deriv χ x

private theorem zero_deriv_tail {f : ℝ → ℂ} (hz : ∀ x : ℝ, 2 < x → f x = 0) :
    ∀ x : ℝ, 2 < x → deriv f x = 0 := by
  intro x hx
  have he : f =ᶠ[𝓝 x] (fun _ => (0 : ℂ)) := by
    filter_upwards [eventually_gt_nhds hx] with y hy
    exact hz y hy
  exact ((hasDerivAt_const x (0 : ℂ)).congr_of_eventuallyEq he).deriv

theorem eulerCut_regular (χ : ℝ → ℂ) (hχ : ContDiff ℝ 3 χ)
    (hz : ∀ x : ℝ, 2 < x → χ x = 0) :
    ContDiff ℝ 2 (eulerCut χ) ∧ ∀ x : ℝ, 2 < x → eulerCut χ x = 0 := by
  have hd : ContDiff ℝ 2 (deriv χ) := (show ContDiff ℝ (2+1) χ from hχ).deriv'
  refine ⟨Complex.ofRealCLM.contDiff.mul hd, ?_⟩
  intro x hx
  rw [eulerCut, zero_deriv_tail hz x hx, mul_zero]

private theorem uniform_cut_bound {f : ℝ → ℂ} (hf : ContDiff ℝ 2 f)
    (hz : ∀ x : ℝ, 2 < x → f x = 0) : ∃ B : ℝ, 0 < B ∧ CutBound f B := by
  have hc : ContDiff ℝ 1 (deriv f) := (show ContDiff ℝ (1+1) f from hf).deriv'
  have hd := hc.continuous_deriv_one
  have hI : IsCompact (Icc (0 : ℝ) 2) := isCompact_Icc
  obtain ⟨b₀, hb₀⟩ := hI.exists_bound_of_continuousOn hf.continuous.continuousOn
  obtain ⟨b₁, hb₁⟩ := hI.exists_bound_of_continuousOn hc.continuous.continuousOn
  obtain ⟨b₂, hb₂⟩ := hI.exists_bound_of_continuousOn hd.continuousOn
  let B := 1 + |b₀| + |b₁| + |b₂|
  have hB : 0 < B := by unfold B; positivity
  refine ⟨B, hB, hf, hz, ?_⟩
  intro x hx
  rcases le_or_gt x 2 with h | h
  · have hx' : x ∈ Icc (0 : ℝ) 2 := ⟨hx, h⟩
    refine ⟨(hb₀ x hx').trans ?_, (hb₁ x hx').trans ?_, (hb₂ x hx').trans ?_⟩ <;>
      unfold B <;> linarith [le_abs_self b₀, le_abs_self b₁, le_abs_self b₂,
        abs_nonneg b₀, abs_nonneg b₁, abs_nonneg b₂]
  · rw [hz x h, zero_deriv_tail hz x h, zero_deriv_tail (zero_deriv_tail hz) x h, norm_zero]
    exact ⟨hB.le, hB.le, hB.le⟩

private theorem deriv_linear_cut (p q : ℂ) {f g : ℝ → ℂ}
    (hf : Differentiable ℝ f) (hg : Differentiable ℝ g) :
    deriv (fun y => p * f y + q * g y) = fun y => p * deriv f y + q * deriv g y := by
  funext x
  exact (((hf x).hasDerivAt.const_mul p).add ((hg x).hasDerivAt.const_mul q)).deriv

private theorem mix_cut_bound {f g : ℝ → ℂ} {p q : ℂ} {A B C D H : ℝ}
    (hf : CutBound f B) (hg : CutBound g D)
    (hp : ‖p‖ ≤ A * H) (hq : ‖q‖ ≤ C * H) :
    CutBound (fun x => p * f x + q * g x) ((A * B + C * D) * H) := by
  have hm (u v : ℂ) (hu : ‖u‖ ≤ B) (hv : ‖v‖ ≤ D) :
      ‖p * u + q * v‖ ≤ (A * B + C * D) * H := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul]
    exact (add_le_add (mul_le_mul hp hu (norm_nonneg _) ((norm_nonneg _).trans hp))
      (mul_le_mul hq hv (norm_nonneg _) ((norm_nonneg _).trans hq))).trans_eq (by ring)
  refine ⟨(contDiff_const.mul hf.1).add (contDiff_const.mul hg.1), ?_, ?_⟩
  · intro x hx
    simp only [hf.2.1 x hx, hg.2.1 x hx, mul_zero, mul_zero, add_zero]
  · intro x hx
    obtain ⟨hf₀, hf₁, hf₂⟩ := hf.2.2 x hx
    obtain ⟨hg₀, hg₁, hg₂⟩ := hg.2.2 x hx
    rw [deriv_linear_cut p q (hf.1.differentiable (by norm_num))
      (hg.1.differentiable (by norm_num)),
      deriv_linear_cut p q hf.1.differentiable_deriv_two hg.1.differentiable_deriv_two]
    exact ⟨hm _ _ hf₀ hg₀, hm _ _ hf₁ hg₁, hm _ _ hf₂ hg₂⟩


def timeAmplitude (ρ : ℝ) (a : ℕ) (s : ℝ) : ℝ := s ^ (-ρ) * (Real.log s)^a

def eulerAmplitude (ρ : ℝ) (a : ℕ) (s : ℝ) : ℝ :=
  s ^ (-ρ) * (-ρ * (Real.log s)^a + (a : ℝ) * (Real.log s)^(a-1))

private theorem amplitude_deriv (ρ : ℝ) (a : ℕ) {s : ℝ} (hs : 0 < s) :
    HasDerivAt (timeAmplitude ρ a) (eulerAmplitude ρ a s / s) s := by
  have h := ((hasDerivAt_id' s).rpow_const (p := -ρ) (Or.inl hs.ne')).fun_mul
    ((Real.hasDerivAt_log hs.ne').fun_pow a)
  convert h using 1
  · rfl
  unfold eulerAmplitude
  rw [Real.rpow_sub_one hs.ne']
  field_simp

private theorem ratio_deriv (r θ : ℝ) {s : ℝ} (hs : 0 < s) :
    HasDerivAt (fun t : ℝ => r / t ^ θ) (-θ * (r / s ^ θ) / s) s := by
  have hS := Real.rpow_pos_of_pos hs θ
  have h := (hasDerivAt_const s r).fun_div
    ((hasDerivAt_id' s).rpow_const (p := θ) (Or.inl hs.ne')) hS.ne'
  convert h using 1
  rw [Real.rpow_sub_one hs.ne']
  field_simp
  ring

/-- The actual Euler time derivative, with the endpoint case a = 0 included. -/
theorem profile_euler_deriv (χ P : ℝ → ℂ) (ρ θ : ℝ) (a : ℕ)
    (hχ : ContDiff ℝ 3 χ) {s : ℝ} (hs : 0 < s) (r : ℝ) :
    (s : ℂ) * deriv (fun t => profile χ P ρ θ a t r) s =
      ((eulerAmplitude ρ a s : ℂ) * χ (r / s ^ θ) +
        (-(θ : ℂ) * (timeAmplitude ρ a s : ℂ)) * eulerCut χ (r / s ^ θ)) * P r := by
  have hdχ : Differentiable ℝ χ := hχ.differentiable (by norm_num)
  have hc := (hdχ (r / s ^ θ)).hasDerivAt.scomp s (ratio_deriv r θ hs)
  have hd := (((amplitude_deriv ρ a hs).ofReal_comp).fun_mul hc).mul_const (P r)
  change (s : ℂ) * deriv (fun t => (timeAmplitude ρ a t : ℂ) *
    (χ ∘ (fun u : ℝ => r / u ^ θ)) t * P r) s = _
  rw [hd.deriv, Complex.real_smul, Function.comp_apply, eulerCut]
  have hs' : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs.ne'
  push_cast
  field_simp

private theorem amplitude_estimates (ρ : ℝ) (a : ℕ) {s : ℝ} (hs : 1 ≤ s) :
    0 ≤ amp ρ a s ∧ ‖(timeAmplitude ρ a s : ℂ)‖ ≤ amp ρ a s ∧
      ‖(eulerAmplitude ρ a s : ℂ)‖ ≤ (|ρ| + (a : ℝ)) * amp ρ a s := by
  have hlog : 0 ≤ Real.log s := Real.log_nonneg hs
  have hp : 0 ≤ s ^ (-ρ) := Real.rpow_nonneg (zero_le_one.trans hs) _
  have hl : (Real.log s)^a ≤ (1 + Real.log s)^a :=
    pow_le_pow_left₀ hlog (by linarith) _
  have hl' : (Real.log s)^(a-1) ≤ (1 + Real.log s)^a :=
    (pow_le_pow_left₀ hlog (show Real.log s ≤ 1 + Real.log s by linarith) (a-1)).trans
      (pow_le_pow_right₀ (by linarith) (Nat.sub_le a 1))
  unfold amp timeAmplitude eulerAmplitude
  simp only [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_nonneg hp,
    abs_of_nonneg (pow_nonneg hlog a)]
  refine ⟨by positivity, mul_le_mul_of_nonneg_left hl hp, ?_⟩
  have hb := abs_add_le (-ρ * (Real.log s)^a) ((a : ℝ) * (Real.log s)^(a-1))
  simp only [abs_mul, abs_neg, abs_of_nonneg (Nat.cast_nonneg a : (0 : ℝ) ≤ (a : ℝ)),
    abs_of_nonneg (pow_nonneg hlog a), abs_of_nonneg (pow_nonneg hlog (a-1))] at hb
  have hu := hb.trans (add_le_add (mul_le_mul_of_nonneg_left hl (abs_nonneg ρ))
    (mul_le_mul_of_nonneg_left hl' (Nat.cast_nonneg a)))
  exact (mul_le_mul_of_nonneg_left hu hp).trans_eq (by ring)


/-- A single constant controls the spatial cutoff for both time jets, for
every scale at least one. The cutoff is independent of the symbol P. -/
theorem temporal (χ : ℝ → ℂ) (ρ θ : ℝ) (a : ℕ) (hχ : ContDiff ℝ 3 χ)
    (hz : ∀ x : ℝ, 2 < x → χ x = 0) :
    ∃ K : ℝ, 0 < K ∧ ∀ s : ℝ, 1 ≤ s → ∀ j : ℕ, j ≤ 1 →
      ∃ ψ : ℝ → ℂ, CutBound ψ (K * amp ρ a s) ∧
        ∀ P : ℝ → ℂ, jet χ P ρ θ a j s = piece ψ P (s ^ θ) := by
  obtain ⟨B, hB, hb⟩ := uniform_cut_bound (hχ.of_le (m := 2) (by norm_num)) hz
  obtain ⟨hc, hc0⟩ := eulerCut_regular χ hχ hz
  obtain ⟨D, hD, hd⟩ := uniform_cut_bound hc hc0
  let A : ℝ := 1 + (|ρ| + (a : ℝ))
  have hA : 1 ≤ A := by unfold A; exact le_add_of_nonneg_right (by positivity)
  have hAp : 0 < A := zero_lt_one.trans_le hA
  refine ⟨A * B + |θ| * D, by positivity, ?_⟩
  intro s hs j _
  obtain ⟨hamp, hbase, hfirst⟩ := amplitude_estimates ρ a hs
  by_cases hj : j = 0
  · have hp : ‖(timeAmplitude ρ a s : ℂ)‖ ≤ A * amp ρ a s :=
      hbase.trans (le_mul_of_one_le_left hamp hA)
    have hq : ‖(0 : ℂ)‖ ≤ |θ| * amp ρ a s := by rw [norm_zero]; positivity
    refine ⟨_, mix_cut_bound hb hd hp hq, ?_⟩
    intro P
    funext r
    simp only [jet, ite_eq_left hj, profile, piece, timeAmplitude, zero_mul, add_zero]
  · have hp : ‖(eulerAmplitude ρ a s : ℂ)‖ ≤ A * amp ρ a s :=
      hfirst.trans (mul_le_mul_of_nonneg_right (by unfold A; linarith) hamp)
    have hq : ‖-(θ : ℂ) * (timeAmplitude ρ a s : ℂ)‖ ≤ |θ| * amp ρ a s := by
      rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left hbase (abs_nonneg θ)
    refine ⟨_, mix_cut_bound hb hd hp hq, ?_⟩
    intro P
    funext r
    rw [jet, ite_eq_right hj]
    exact profile_euler_deriv χ P ρ θ a hχ (zero_lt_one.trans_le hs) r

#print axioms eulerCut_regular
#print axioms profile_euler_deriv

end HBL.V7.Item35
end

noncomputable section
namespace HBL.V7.Item35

/-- All logarithmic factors are absorbed at any strictly positive loss.
This is uniform on the whole range s ≥ 1. -/
theorem absorb_log (n : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∃ D : ℝ, 0 < D ∧ ∀ s : ℝ, 1 ≤ s → (1 + Real.log s) ^ n ≤ D * s ^ ε := by
  let δ := ε / ((n:ℝ) + 1)
  have hd : 0 < δ := by unfold δ; positivity
  refine ⟨(1 + 1/δ)^n, by positivity, ?_⟩
  intro s hs
  have sp : 0 < s := by linarith
  have ht : 1 + Real.log s ≤ (1+1/δ) * s ^ δ := by
    rw [add_mul, one_mul, div_mul_eq_mul_div, one_mul]
    exact add_le_add (Real.one_le_rpow hs hd.le) (Real.log_le_rpow_div sp.le hd)
  have he : δ * (n:ℝ) ≤ ε := by
    have hi : δ * ((n:ℝ)+1) = ε := div_mul_cancel₀ ε (by positivity)
    nlinarith
  have hl := Real.log_nonneg hs
  refine (pow_le_pow_left₀ (by positivity) ht n).trans ?_
  rw [mul_pow, ← Real.rpow_mul_natCast sp.le]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hs he) (by positivity)

#print axioms absorb_log
end HBL.V7.Item35
end

/-! Sharp power saturation for the radial energies in v7, item 35.
The second energy uses the two summands in the paper's radial norm.
The logarithm comes from integration against dr/(1+r), including the
critical exponents. The bounds cover the fixed inner region as well. -/

noncomputable section
open MeasureTheory Set
open scoped ContDiff
namespace HBL.V7.Item35

def density (f : ℝ → ℂ) (m : ℕ) (r : ℝ) : ℝ :=
  if m = 1 then (‖deriv f r‖ * r)^2
  else (‖deriv (deriv f) r‖ * r)^2 + ‖deriv f r‖^2

def energy (f : ℝ → ℂ) (m : ℕ) : ℝ :=
  ∫ r in Ioi (0:ℝ), density f m r

def hNorm (f : ℝ → ℂ) (m : ℕ) := Real.sqrt (energy f m)
def xNorm (f : ℝ → ℂ) := Real.sqrt (energy f 1 + energy f 2)
def growth (μ : ℝ) (m : ℕ) := max (μ + 3/2 - (m : ℝ)) 0
def order (ρ θ μ : ℝ) := ρ - θ * max (μ + 1/2) 0

theorem growth_nonneg (μ : ℝ) (m : ℕ) : 0 ≤ growth μ m := le_max_right _ _

theorem log_range {s θ r : ℝ} (hs : 1 ≤ s) (hθ : θ ≤ 1) (hr : 0 ≤ r)
    (hr' : r ≤ 2 * s ^ θ) :
    1 + Real.log (1+r) ≤ 3 * (1+Real.log s) := by
  have sp : 0 < s := by linarith
  have ht := Real.rpow_le_rpow_of_exponent_le hs hθ
  rw [Real.rpow_one] at ht
  have hh := Real.log_le_log (show 0 < 1+r by linarith) (show 1+r ≤ 3*s by linarith)
  rw [Real.log_mul (by norm_num) sp.ne'] at hh
  linarith [Real.log_nonneg hs, Real.log_le_sub_one_of_pos (show (0:ℝ)<3 by norm_num)]

/-- Use the common logarithmic majorant even at the borderline powers. -/
theorem log_integral_bound {f : ℝ → ℝ} {S A : ℝ} (hS : 0 ≤ S)
    (hc : Continuous f) (hz : ∀ r : ℝ, S < r → f r = 0)
    (hb : ∀ r : ℝ, 0 ≤ r → r ≤ S → f r * (1+r) ≤ A) :
    IntegrableOn f (Ioi 0) ∧ (∫ r in Ioi (0:ℝ), f r) ≤ A * Real.log (1+S) := by
  have hi : IntegrableOn f (Ioc 0 S) := hc.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have he : EqOn (fun _ : ℝ => (0:ℝ)) f (Ioi S) := fun r hr => (hz r hr).symm
  have ho : IntegrableOn f (Ioi S) :=
    (integrableOn_zero (μ := volume)).congr_fun he measurableSet_Ioi
  constructor
  · rw [← Ioc_union_Ioi_eq_Ioi hS]
    exact hi.union ho
  have hzero : (∫ r in Ioi S, f r) = 0 := by
    rw [setIntegral_congr_fun measurableSet_Ioi he.symm]
    simp
  have hc' : ContinuousOn (fun r : ℝ => A * (1 / (1+r))) (Icc 0 S) := by
    exact continuousOn_const.mul (continuousOn_const.div
      (continuousOn_const.add continuousOn_id) (by
        intro r hr
        change 1+r ≠ 0
        linarith [hr.1]))
  rw [← Ioc_union_Ioi_eq_Ioi hS,
    setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi hi ho, hzero, add_zero]
  calc
    _ ≤ ∫ r in Ioc (0:ℝ) S, A * (1 / (1+r)) := by
      apply setIntegral_mono_on hi (hc'.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
        measurableSet_Ioc
      intro r hr
      rw [← mul_div_assoc, mul_one]
      exact (le_div_iff₀ (by linarith [hr.1])).2 (hb r hr.1.le hr.2)
    _ = _ := by
      rw [integral_const_mul, ← intervalIntegral.integral_of_le hS,
        intervalIntegral.integral_comp_add_left (fun r : ℝ => 1 / r) 1,
        integral_one_div_of_pos (by norm_num) (by linarith)]
      simp

theorem weight_shift (p : ℝ) (L : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    weight (p-1) L r * r ≤ weight p L r := by
  have hp : 0 < 1+r := by linarith
  have hl := Real.log_nonneg (show 1 ≤ 1+r by linarith)
  unfold weight
  calc
    _ ≤ (1+r)^(p-1) * (1+Real.log (1+r))^L * (1+r) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = _ := by
      have h := Real.rpow_add hp (p-1) 1
      rw [sub_add_cancel, Real.rpow_one] at h
      rw [h]
      ring

theorem density_bound {P : ℝ → ℂ} {μ C : ℝ} {L : ℕ}
    (hP : SymbolBound P μ L C) (hC : 0 ≤ C) {m : ℕ} (hm : m = 1 ∨ m = 2)
    {r : ℝ} (hr : 0 ≤ r) :
    density P m r ≤ 2 * (C * weight (μ+1-m) L r)^2 := by
  obtain ⟨_,h1,h2⟩ := hP.2 r hr
  have b1 : ‖deriv P r‖ * r ≤ C * weight μ L r := by
    refine (mul_le_mul_of_nonneg_right h1 hr).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (weight_shift μ L hr) hC
  have b2 : ‖deriv (deriv P) r‖ * r ≤ C * weight (μ-1) L r := by
    refine (mul_le_mul_of_nonneg_right h2 hr).trans ?_
    rw [mul_assoc, show μ-2 = μ-1-1 by ring]
    exact mul_le_mul_of_nonneg_left (weight_shift (μ-1) L hr) hC
  rcases hm with rfl | rfl
  · simp only [density, ite_true, Nat.cast_one, add_sub_cancel_right]
    nlinarith [sq_le_sq' (show -(C * weight μ L r) ≤ ‖deriv P r‖ * r by
      linarith [show 0 ≤ ‖deriv P r‖ * r by positivity]) b1, sq_nonneg (C * weight μ L r)]
  · norm_num [density, show μ+1-2 = μ-1 by ring]
    have a := pow_le_pow_left₀ (show 0 ≤ ‖deriv (deriv P) r‖ * r by positivity) b2 2
    have b := pow_le_pow_left₀ (norm_nonneg _) h1 2
    linarith

def gain (s θ μ : ℝ) (m L : ℕ) :=
  (3 : ℝ) ^ growth μ m * 3 ^ L * s ^ (θ * growth μ m) * (1+Real.log s)^L

theorem gain_pos {s : ℝ} (hs : 1 ≤ s) (θ μ : ℝ) (m L : ℕ) :
    0 < gain s θ μ m L := by
  have sp : 0 < s := by linarith
  have hl := Real.log_nonneg hs
  unfold gain
  positivity

theorem weight_majorant {s θ μ r : ℝ} {m L : ℕ}
    (hs : 1 ≤ s) (ht : 0 ≤ θ) (ht' : θ ≤ 1) (hr : 0 ≤ r) (hu : r ≤ 2 * s ^ θ) :
    weight (μ+1-m) L r ^ 2 * (1+r) ≤ gain s θ μ m L ^ 2 := by
  have sp : 0 < s := by linarith
  have rp : 0 < 1+r := by linarith
  have hr1 : 1 ≤ 1+r := by linarith
  have hl := Real.log_nonneg hr1
  have hhalf : ((1+r) ^ ((1:ℝ)/2)) ^ 2 = 1+r := by
    rw [← Real.rpow_mul_natCast rp.le]
    norm_num
  have he : weight (μ+1-m) L r * (1+r) ^ ((1:ℝ)/2) =
      (1+r) ^ (μ + 3/2 - (m:ℝ)) * (1+Real.log (1+r)) ^ L := by
    unfold weight
    rw [mul_right_comm, ← Real.rpow_add rp]
    ring_nf
  have hb : (1+r) ^ (μ + 3/2 - (m:ℝ)) ≤ (3:ℝ) ^ growth μ m * s ^ (θ * growth μ m) := by
    have hu' : 1+r ≤ 3 * s ^ θ := by linarith [Real.one_le_rpow hs ht]
    rw [Real.rpow_mul sp.le, ← Real.mul_rpow (by norm_num) (by positivity)]
    exact (Real.rpow_le_rpow_of_exponent_le hr1 (le_max_left _ _)).trans
      (Real.rpow_le_rpow rp.le hu' (growth_nonneg _ _))
  have hb' := pow_le_pow_left₀ (show 0 ≤ 1+Real.log (1+r) by linarith)
    (log_range hs ht' hr hu) L
  rw [mul_pow] at hb'
  calc
    _ = (weight (μ+1-m) L r * (1+r) ^ ((1:ℝ)/2)) ^ 2 := by
      rw [mul_pow, hhalf]
    _ ≤ _ := by
      rw [he]
      apply pow_le_pow_left₀ (by positivity)
      unfold gain
      refine (mul_le_mul hb hb' (by positivity) (by positivity)).trans_eq ?_
      ring

theorem integrated_density {f : ℝ → ℂ} {s θ μ C : ℝ} {m L : ℕ}
    (hs : 1 ≤ s) (ht : 0 ≤ θ) (ht' : θ ≤ 1) (hm : m = 1 ∨ m = 2)
    (hP : SymbolBound f μ L C) (hC : 0 ≤ C)
    (hz : ∀ r : ℝ, 2*s^θ < r → deriv f r = 0 ∧ deriv (deriv f) r = 0) :
    IntegrableOn (density f m) (Ioi 0) ∧
    hNorm f m ≤ 3 * C * gain s θ μ m L * (1 + Real.log s) := by
  have sp : 0 < s := by linarith
  have h1 : ContDiff ℝ 1 (deriv f) := (show ContDiff ℝ (1+1) f from hP.1).deriv'
  have h2 : ContDiff ℝ 0 (deriv (deriv f)) := (show ContDiff ℝ (0+1) (deriv f) from h1).deriv'
  have hc : Continuous (density f m) := by
    unfold density
    by_cases h : m = 1
    · simp only [h, ite_true]
      exact (h1.continuous.norm.mul continuous_id).pow 2
    · simp only [h, ite_false]
      exact ((h2.continuous.norm.mul continuous_id).pow 2).add (h1.continuous.norm.pow 2)
  have hzero : ∀ r : ℝ, 2*s^θ < r → density f m r = 0 := by
    intro r hr
    obtain ⟨u,v⟩ := hz r hr
    simp [density, v, u]
  have hbound : ∀ r : ℝ, 0 ≤ r → r ≤ 2*s^θ →
      density f m r * (1+r) ≤ 2 * (C * gain s θ μ m L)^2 := by
    intro r hr hu
    refine (mul_le_mul_of_nonneg_right (density_bound hP hC hm hr)
      (show 0 ≤ 1+r by linarith)).trans ?_
    have hb := weight_majorant (μ := μ) (m := m) (L := L) hs ht ht' hr hu
    convert mul_le_mul_of_nonneg_left hb (show 0 ≤ 2*C^2 by positivity) using 1 <;> ring
  obtain ⟨hi,hb⟩ := log_integral_bound (by positivity) hc hzero hbound
  have hl := Real.log_nonneg hs
  have hg := gain_pos hs θ μ m L
  refine ⟨hi,Real.sqrt_le_iff.mpr ⟨by positivity, hb.trans ?_⟩⟩
  have hh := log_range hs ht' (show 0 ≤ 2*s^θ by positivity) le_rfl
  have hh' : 2 * Real.log (1 + 2*s^θ) ≤ 9 * (1+Real.log s)^2 := by
    nlinarith [sq_nonneg (Real.log s)]
  convert mul_le_mul_of_nonneg_left hh' (sq_nonneg (C * gain s θ μ m L)) using 1 <;> ring

#print axioms log_integral_bound
end HBL.V7.Item35
end

/-! Uniform estimates in the radial norms appearing in the manuscript.
The positive part in the power is essential for compactly supported data. -/

noncomputable section
open MeasureTheory Set
open scoped ContDiff
namespace HBL.V7.Item35

def rate (s ρ θ μ : ℝ) (m a L : ℕ) :=
  s ^ (-ρ + θ * growth μ m) * (1+Real.log s) ^ (a+L+1)

theorem growth_le {m : ℕ} (hm : m = 1 ∨ m = 2) (μ : ℝ) :
    growth μ m ≤ max (μ+1/2) 0 := by
  unfold growth
  apply max_le_max _ le_rfl
  rcases hm with rfl | rfl <;> norm_num <;> linarith

theorem uniform_bound {s ρ θ μ C K : ℝ} {m a L : ℕ}
    (hC : 0 ≤ C) (hK : 0 ≤ K) (hs : 1 ≤ s) (hm : m = 1 ∨ m = 2) :
    3 * (20 * (K * amp ρ a s) * C) * gain s θ μ m L * (1 + Real.log s) ≤
      (60*K*C*3^max (μ+1/2) 0 * 3^L) * rate s ρ θ μ m a L := by
  have sp : 0 < s := by linarith
  have hl := Real.log_nonneg hs
  have hg := Real.rpow_le_rpow_of_exponent_le (show (1:ℝ) ≤ 3 by norm_num) (growth_le hm μ)
  unfold amp gain rate
  rw [Real.rpow_add sp, pow_succ, pow_add]
  calc
    _ = 3 ^ growth μ m * (60*K*C*3^L*s^(-ρ)*s^(θ*growth μ m)*
          (1+Real.log s)^a*(1+Real.log s)^L*(1+Real.log s)) := by ring
    _ ≤ _ := by
      refine (mul_le_mul_of_nonneg_right hg (by positivity)).trans_eq ?_
      ring

theorem rate_le {s ρ θ μ : ℝ} {m a L : ℕ}
    (hs : 1 ≤ s) (ht : 0 ≤ θ) (hm : m = 1 ∨ m = 2) :
    rate s ρ θ μ m a L ≤ s ^ (-order ρ θ μ) * (1+Real.log s) ^ (a+L+1) := by
  have hl := Real.log_nonneg hs
  unfold rate order
  refine mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hs ?_) (by positivity)
  linarith [mul_le_mul_of_nonneg_left (growth_le hm μ) ht]

theorem xNorm_add (f : ℝ → ℂ) : xNorm f ≤ hNorm f 1 + hNorm f 2 := by
  have he (m : ℕ) : 0 ≤ energy f m := by
    unfold energy
    apply integral_nonneg
    intro r
    unfold density
    split <;> positivity
  unfold xNorm hNorm
  refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  rw [add_sq, Real.sq_sqrt (he 1), Real.sq_sqrt (he 2)]
  linarith [show 0 ≤ 2 * Real.sqrt (energy f 1) * Real.sqrt (energy f 2) by positivity]

theorem xNorm_bound {s ρ θ μ C D ε : ℝ} {a L : ℕ} {f : ℝ → ℂ}
    (hC : 0 ≤ C) (hs : 1 ≤ s) (ht : 0 ≤ θ)
    (hb : ∀ m : ℕ, m = 1 ∨ m = 2 → hNorm f m ≤ C * rate s ρ θ μ m a L)
    (hd : (1+Real.log s)^(a+L+1) ≤ D*s^ε) :
    xNorm f ≤ (2*C*D) * s ^ (-order ρ θ μ + ε) := by
  have sp : 0 < s := by linarith
  have bound (m : ℕ) (hm : m = 1 ∨ m = 2) :
      hNorm f m ≤ C * (s ^ (-order ρ θ μ) * (D * s ^ ε)) := by
    refine (hb m hm).trans (mul_le_mul_of_nonneg_left ?_ hC)
    exact (rate_le hs ht hm).trans (mul_le_mul_of_nonneg_left hd (by positivity))
  rw [Real.rpow_add sp]
  refine (xNorm_add f).trans ?_
  linarith [bound 1 (.inl rfl), bound 2 (.inr rfl)]

/-- The exact corrected estimate, uniformly for both time jets and
both spatial orders. No norm bound or derivative of the cutoff product
is assumed. The exponent loss is arbitrary and positive. -/
theorem original35_corrected (χ P : ℝ → ℂ) (ρ θ μ : ℝ) (a L : ℕ)
    (hθ : 0 < θ) (hθ' : θ < 1/2)
    (hχ : ContDiff ℝ 3 χ) (hz : ∀ x : ℝ, 2 < x → χ x = 0)
    (hP : ∃ C : ℝ, 0 < C ∧ SymbolBound P μ L C) :
    (∃ M : ℝ, 0 < M ∧ ∀ s : ℝ, 1 ≤ s → ∀ j : ℕ, j ≤ 1 →
      ∀ m : ℕ, m = 1 ∨ m = 2 →
      IntegrableOn (density (jet χ P ρ θ a j s) m) (Ioi 0) ∧
      hNorm (jet χ P ρ θ a j s) m ≤ M * rate s ρ θ μ m a L) ∧
    (∀ ε : ℝ, 0 < ε → ∃ D : ℝ, 0 < D ∧ ∀ s : ℝ, 1 ≤ s → ∀ j : ℕ, j ≤ 1 →
      xNorm (jet χ P ρ θ a j s) ≤ D * s ^ (-order ρ θ μ + ε)) ∧
    order ρ (1/4) μ = ρ - max (μ+1/2) 0 / 4 := by
  obtain ⟨C,hC,hP⟩ := hP
  obtain ⟨K,hK,ht⟩ := temporal χ ρ θ a hχ hz
  let M : ℝ := 60*K*C*3^max (μ+1/2) 0 * 3^L
  have hM : 0 < M := by unfold M; positivity
  have est (s : ℝ) (hs : 1 ≤ s) (j : ℕ) (hj : j ≤ 1) (m : ℕ) (hm : m = 1 ∨ m = 2) :
      IntegrableOn (density (jet χ P ρ θ a j s) m) (Ioi 0) ∧
      hNorm (jet χ P ρ θ a j s) m ≤ M * rate s ρ θ μ m a L := by
    obtain ⟨ψ,hψ,he⟩ := ht s hs j hj
    have sp : 0 < s := by linarith
    have hl := Real.log_nonneg hs
    have hB : 0 ≤ K * amp ρ a s := by unfold amp; positivity
    obtain ⟨hb,hz'⟩ := spatial ψ P μ L C _ _ hP hψ hC.le hB (Real.one_le_rpow hs hθ.le)
    rw [he P]
    obtain ⟨hi,hg⟩ := integrated_density hs hθ.le (by linarith) hm hb (by positivity) hz'
    exact ⟨hi, hg.trans (uniform_bound hC.le hK.le hs hm)⟩
  refine ⟨⟨M,hM,est⟩,?_,by unfold order; ring⟩
  intro ε hε
  obtain ⟨D,hD,habs⟩ := absorb_log (a+L+1) ε hε
  refine ⟨2*M*D,by positivity,?_⟩
  intro s hs j hj
  exact xNorm_bound (a := a) (L := L) hM.le hs hθ.le
    (fun m hm => (est s hs j hj m hm).2) (habs s hs)

#print axioms spatial
#print axioms temporal
#print axioms integrated_density
#print axioms uniform_bound
#print axioms xNorm_bound
#print axioms original35_corrected
end HBL.V7.Item35
end
