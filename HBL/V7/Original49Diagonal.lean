module
public import HBL.V7.Original49Kernels

/-! Weighted Duhamel estimates after conjugating the diagonal evolution
back to the working coordinates. The stable datum at S is zero. -/
@[expose] public section
noncomputable section
open MeasureTheory Set
namespace HBL.V7.Item49

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {S m μ e C B : ℝ}

def Bound (S m : ℝ) (f : ℝ → E) (B : ℝ) : Prop :=
  ∀ t ≥ S, t^(m+1) * ‖f t‖ ≤ B

structure Split (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (S m μ e C : ℝ) where
  hS : 0 < S
  hc : 0 ≤ C
  hμ : 0 ≤ μ
  hm : μ < m
  he : 0 < e
  late : 2*m-μ ≤ e*S
  U : ℝ → ℝ → E →L[ℝ] E
  V : ℝ → ℝ → E →L[ℝ] E
  terminal : ∀ s ≥ S, ∀ t ≥ s, ∀ x, ‖U s t x‖ ≤ C*(t/s)^μ*‖x‖
  stable : ∀ t ≥ S, ∀ s ≥ t, ∀ x, ‖V s t x‖ ≤ C*Real.exp (-e*(s-t))*‖x‖

def gain (m μ C : ℝ) := 2*C/(m-μ)

namespace Split
variable (A : Split E S m μ e C) {f g : ℝ → E}

def Meas (f : ℝ → E) : Prop := ∀ s ≥ S,
  AEStronglyMeasurable (fun t => A.U s t (f t)) (volume.restrict (Ioi s)) ∧
  AEStronglyMeasurable (fun t => A.V s t (f t)) (volume.restrict (Ioc S s))

def D (f : ℝ → E) (s : ℝ) : E :=
  (∫ t in Ioc S s, A.V s t (f t)) - ∫ t in Ioi s, A.U s t (f t)

theorem diagonal (hmf : A.Meas f) (hb : 0 ≤ B) (hf : Bound S m f B)
    {s : ℝ} (hs : S ≤ s) :
    IntegrableOn (fun t => A.U s t (f t)) (Ioi s) ∧
    IntegrableOn (fun t => A.V s t (f t)) (Ioc S s) ∧
    s^m * ‖A.D f s‖ ≤ gain m μ C * B := by
  have h := A.hS.trans_le hs
  obtain ⟨hfut,hfut'⟩ := future (C := C) (B := B) h A.hm _ (hmf s hs).1
    (fun t ht => kernel_row h (h.trans ht) A.hc _ _
      (A.terminal s hs t ht.le (f t)) (hf t (hs.trans ht.le)))
  have hmp : m < 2*m-μ := by linarith [A.hm]
  have hpow : ∀ t ∈ Ioc S s,
      ‖A.V s t (f t)‖ ≤ C*B/s^(2*m-μ)*t^(2*m-μ-m-1) := by
    intro t ht
    have ht' := A.hS.trans ht.1
    have hpt : 2*m-μ ≤ e*t := A.late.trans (mul_le_mul_of_nonneg_left ht.1.le A.he.le)
    have hz := exp_to_power ht' ht.2 (by linarith [A.hm,A.hμ] : 0 ≤ 2*m-μ) hpt
    apply kernel_row h ht' A.hc (f t) _ _ (hf t ht.1.le)
    exact (A.stable t ht.1.le s ht.2 (f t)).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hz A.hc) (norm_nonneg _))
  obtain ⟨hpast,hpast'⟩ := past A.hS hs hmp A.hc hb _ (hmf s hs).2 hpow
  refine ⟨hfut,hpast,?_⟩
  unfold D
  refine (mul_le_mul_of_nonneg_left (norm_sub_le _ _) (Real.rpow_pos_of_pos h m).le).trans ?_
  rw [mul_add]
  exact (add_le_add hpast' hfut').trans_eq (by
    rw [show 2*m-μ-m=m-μ by ring]
    unfold gain
    ring)

theorem diag_sub (mf : A.Meas f) (mg : A.Meas g)
    (hf : ∃ b : ℝ, 0 ≤ b ∧ Bound S m f b)
    (hg : ∃ b : ℝ, 0 ≤ b ∧ Bound S m g b)
    (hb : 0 ≤ B) (h : Bound S m (f-g) B) {s : ℝ} (hs : S ≤ s) :
    s^m * ‖A.D f s - A.D g s‖ ≤ gain m μ C * B := by
  obtain ⟨_,hf₀,hf⟩ := hf
  obtain ⟨_,hg₀,hg⟩ := hg
  obtain ⟨hu,hv,_⟩ := A.diagonal mf hf₀ hf hs
  obtain ⟨hu',hv',_⟩ := A.diagonal mg hg₀ hg hs
  have mfg : A.Meas (f-g) := by
    intro t ht
    simp only [Pi.sub_apply,map_sub]
    exact ⟨(mf t ht).1.sub (mg t ht).1,(mf t ht).2.sub (mg t ht).2⟩
  have h' := (A.diagonal mfg hb h hs).2.2
  simp only [D,Pi.sub_apply,map_sub, integral_sub hv hv',integral_sub hu hu'] at h'
  unfold D
  rwa [sub_sub_sub_comm]

#print axioms diagonal
#print axioms diag_sub
end Split
end HBL.V7.Item49
