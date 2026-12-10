module
public import HBL.V7.Original45Frame
import all HBL.V7.Original35Corrected

/-! Multiplication by a genuine cutoff of actual logarithmic-kernel remainders.
There is no compact-support assumption on the integral before multiplication. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped Topology
namespace HBL.V7.Item45
open Item35 Item40 Original32

def Cap (f : ℝ → ℂ) (B : ℝ) : Prop :=
  ∀ r : ℝ, 0 < r → r < 3 →
    DifferentiableAt ℝ f r ∧ DifferentiableAt ℝ (deriv f) r ∧
    ‖f r‖ ≤ B ∧ ‖deriv f r‖ ≤ B ∧ ‖deriv (deriv f) r‖ ≤ B

def mask (χ f : ℝ → ℂ) (r : ℝ) := χ r * f r

theorem mask_bound {χ f : ℝ → ℂ} {B C : ℝ} (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hχ : Cap χ B) (hz : ∀ y : ℝ, 2 < y → χ y = 0) (hf : Cap f C) :
    valid (mask χ f) ∧ ∀ m : ℕ, m = 1 ∨ m = 2 → hNorm (mask χ f) m ≤ 12*B*C := by
  have d (r : ℝ) (h : 0 < r) (h' : r < 3) :
      HasDerivAt (mask χ f) (deriv χ r * f r + χ r * deriv f r) r :=
    (hχ r h h').1.hasDerivAt.mul (hf r h h').1.hasDerivAt
  have dd (r : ℝ) (h : 0 < r) (h' : r < 3) :
      HasDerivAt (deriv (mask χ f))
        ((deriv (deriv χ) r * f r + deriv χ r * deriv f r) +
        (deriv χ r * deriv f r + χ r * deriv (deriv f) r)) r := by
    apply (((hχ r h h').2.1.hasDerivAt.mul (hf r h h').1.hasDerivAt).add
      ((hχ r h h').1.hasDerivAt.mul (hf r h h').2.1.hasDerivAt)).congr_of_eventuallyEq
    filter_upwards [Ioo_mem_nhds h h'] with x hx using (d x hx.1 hx.2).deriv
  have out (r : ℝ) (h : 2 < r) : mask χ f =ᶠ[𝓝 r] (fun _ => 0) := by
    filter_upwards [Ioi_mem_nhds h] with y hy using by rw [mask,hz y hy,zero_mul]
  have reg (r : ℝ) (h : 0 < r) :
      DifferentiableAt ℝ (mask χ f) r ∧ DifferentiableAt ℝ (deriv (mask χ f)) r := by
    by_cases hx : 2 < r
    · refine ⟨(differentiableAt_const _).congr_of_eventuallyEq (out r hx),?_⟩
      apply DifferentiableAt.congr_of_eventuallyEq _ (out r hx).deriv
      simp
    · exact ⟨(d r h (by linarith)).differentiableAt,(dd r h (by linarith)).differentiableAt⟩
  have bd (m : ℕ) (r : ℝ) (h : 0 < r) (hr : r ≤ 2) :
      density (mask χ f) m r ≤ 68*(B*C)^2 := by
    have h' : r < 3 := by linarith
    obtain ⟨_,_,x,y,z⟩ := hχ r h h'
    obtain ⟨_,_,u,v,w⟩ := hf r h h'
    have mul {a b : ℂ} (ha : ‖a‖ ≤ B) (hb : ‖b‖ ≤ C) : ‖a*b‖ ≤ B*C :=
      (norm_mul a b).le.trans (mul_le_mul ha hb (norm_nonneg _) hB)
    have h1 : ‖deriv (mask χ f) r‖ ≤ 2*(B*C) := by
      rw [(d r h h').deriv,two_mul]
      exact (norm_add_le _ _).trans (add_le_add (mul y u) (mul x v))
    have h2 : ‖deriv (deriv (mask χ f)) r‖ ≤ 4*(B*C) := by
      rw [(dd r h h').deriv,show 4*(B*C) = (B*C+B*C)+(B*C+B*C) by ring]
      exact (norm_add_le _ _).trans (add_le_add
        ((norm_add_le _ _).trans (add_le_add (mul z u) (mul y v)))
        ((norm_add_le _ _).trans (add_le_add (mul y v) (mul x w))))
    have h3 := pow_le_pow_left₀ (by positivity) (mul_le_mul h1 hr h.le (by positivity)) 2
    have h4 := pow_le_pow_left₀ (by positivity) (mul_le_mul h2 hr h.le (by positivity)) 2
    have h5 := pow_le_pow_left₀ (norm_nonneg _) h1 2
    unfold density
    split
    · nlinarith only [h3,sq_nonneg (B*C)]
    · nlinarith only [h4,h5]
  have E (m : ℕ) :
      IntegrableOn (density (mask χ f) m) (Ioi 0) ∧ hNorm (mask χ f) m ≤ 12*B*C := by
    let F := density (mask χ f) m
    have hme : Measurable F := by
      unfold F density
      by_cases hm : m = 1
      · simp only [hm, ite_true]
        exact ((measurable_deriv _).norm.mul measurable_id).pow_const _
      simp only [ite_eq_right hm]
      exact (((measurable_deriv _).norm.mul measurable_id).pow_const _).add
        ((measurable_deriv _).norm.pow_const _)
    have hi : IntegrableOn (fun _ : ℝ => 68*(B*C)^2) (Ioc (0:ℝ) 2) :=
      continuousOn_const.integrableOn_Icc.mono_set Ioc_subset_Icc_self
    have hj : IntegrableOn F (Ioc 0 2) := by
      refine hi.mono' hme.aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
      rw [Real.norm_of_nonneg (by unfold F density; split <;> positivity)]
      exact bd m r hr.1 hr.2
    have hz' : EqOn F (fun _ => 0) (Ioi 2) := by
      intro r hr
      unfold F density
      rw [(out r hr).deriv.deriv_eq,(out r hr).deriv_eq]
      simp
    have hk : IntegrableOn F (Ioi 2) :=
      (integrableOn_zero (μ := volume)).congr_fun hz'.symm measurableSet_Ioi
    have he : energy (mask χ f) m ≤ (12*B*C)^2 := by
      change (∫ r in Ioi (0:ℝ), F r) ≤ _
      rw [← Ioc_union_Ioi_eq_Ioi (by norm_num : (0:ℝ) ≤ 2),
        setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi hj hk,
        setIntegral_congr_fun measurableSet_Ioi hz',integral_zero,add_zero]
      apply (setIntegral_mono_on hj hi measurableSet_Ioc (fun r hr => bd m r hr.1 hr.2)).trans
      rw [setIntegral_const,Real.volume_real_Ioc_of_le (by norm_num : (0:ℝ) ≤ 2), smul_eq_mul]
      nlinarith only [sq_nonneg (B*C)]
    exact ⟨by rw [← Ioc_union_Ioi_eq_Ioi (by norm_num : (0:ℝ) ≤ 2)]
              exact hj.union hk,Real.sqrt_le_iff.mpr ⟨by positivity,he⟩⟩
  exact ⟨⟨reg,fun m _ => (E m).1⟩,fun m _ => (E m).2⟩

#print axioms mask_bound
end HBL.V7.Item45
