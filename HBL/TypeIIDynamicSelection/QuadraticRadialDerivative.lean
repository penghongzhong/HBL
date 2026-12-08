import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic

/-! Endpoint derivative bounds for regular three-dimensional radial
Poisson solutions with forcing O((1+r²)⁻¹). -/
noncomputable section
open Set Filter
open scoped Topology
namespace HBL.TypeIIDynamicSelection.QuadraticRadialDerivative

/-- Finiteness at the origin excludes the homogeneous 1/r term. -/
theorem regular_radial_derivatives {T : ℝ → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hT : ContinuousOn T (Ici 0))
    (reg : ∀ t, 0 < t → DifferentiableAt ℝ T t ∧ DifferentiableAt ℝ (deriv T) t)
    (lap : ∀ t, 0 < t → |deriv (deriv T) t+2/t*deriv T t| ≤ C/(1+t^2)) {r : ℝ} (hr : 0 < r) :
    |deriv T r| ≤ 2*C*r/(1+r^2) ∧ |deriv (deriv T) r| ≤ 5*C/(1+r^2) := by
  let F := fun t : ℝ => t^2*deriv T t
  let M := 2*C*r^2/(1+r^2)
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have d (t : ℝ) (ht : 0 < t) : HasDerivAt F (t^2*(deriv (deriv T) t+2/t*deriv T t)) t := by
    apply (((hasDerivAt_id t).pow 2).mul (reg t ht).2.hasDerivAt).congr_deriv
    dsimp
    field_simp
    ring
  have db (t : ℝ) (ht : 0 < t) (htr : t ≤ r) : |t^2*(deriv (deriv T) t+2/t*deriv T t)| ≤ M := by
    rw [abs_mul,abs_of_nonneg (sq_nonneg _)]
    have a := mul_le_mul_of_nonneg_left (lap t ht) (sq_nonneg t)
    refine a.trans ?_
    change t^2*(C/(1+t^2)) ≤ 2*C*r^2/(1+r^2)
    rw [mul_div_assoc',div_le_div_iff₀ (by positivity) (by positivity)]
    have hs := pow_le_pow_left₀ ht.le htr 2
    nlinarith only [mul_le_mul_of_nonneg_left hs hC,mul_nonneg hC (mul_nonneg (sq_nonneg r) (sq_nonneg t)),
      mul_nonneg hC (sq_nonneg r)]
  have cc : ContinuousOn (fun t => |T t|) (Icc 0 r) :=
    (hT.mono Icc_subset_Ici_self).abs
  obtain ⟨b,hbr,hb⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hr.le) cc
  let B := |T b|+1
  have hB : 0 < B := by dsimp [B]; positivity
  have est : |F r| ≤ M*r := by
    apply le_of_forall_pos_le_add
    intro eps heps
    let δ := min (r/4) (eps/(16*B))
    have hd : 0 < δ := lt_min (by positivity) (by positivity)
    have hδ : δ ≤ r/4 := min_le_left _ _
    have hδ' : δ ≤ eps/(16*B) := min_le_right _ _
    have h2δ : δ < 2*δ := by linarith
    have h2r : 2*δ < r := by linarith
    have hdT : DifferentiableOn ℝ T (Ioo δ (2*δ)) := fun t ht =>
      (reg t (hd.trans ht.1)).1.differentiableWithinAt
    obtain ⟨v,hv,hv'⟩ := exists_deriv_eq_slope T h2δ
      (hT.mono (fun t ht => hd.le.trans ht.1)) hdT
    have hv0 := hd.trans hv.1
    have hvr := hv.2.trans h2r
    have hTv : |T (2*δ)-T δ| ≤ 2*B := by
      have h := abs_sub (T (2*δ)) (T δ)
      have b1 : |T (2*δ)| ≤ |T b| := hb ⟨by linarith,h2r.le⟩
      have b2 : |T δ| ≤ |T b| := hb ⟨hd.le,by linarith⟩
      dsimp [B]
      linarith
    have hfv : |F v| ≤ eps := by
      dsimp only [F]
      rw [hv',show 2*δ-δ=δ by ring,abs_mul,abs_of_nonneg (sq_nonneg _),abs_div,abs_of_pos hd,← mul_div_assoc]
      apply (div_le_iff₀ hd).2
      have he := (le_div_iff₀ (show 0 < 16*B by positivity)).mp hδ'
      have hprod := mul_le_mul (pow_le_pow_left₀ hv0.le hv.2.le 2) hTv (abs_nonneg _) (sq_nonneg (2*δ))
      nlinarith only [hprod,mul_le_mul_of_nonneg_right he hd.le,
        mul_nonneg (sq_nonneg δ) hB.le]
    have cF : ContinuousOn F (Icc v r) := fun t ht =>
      (d t (hv0.trans_le ht.1)).continuousAt.continuousWithinAt
    obtain ⟨w,hw,hw'⟩ := exists_hasDerivAt_eq_slope F
      (fun t => t^2*(deriv (deriv T) t+2/t*deriv T t)) hvr cF (fun t ht => d t (hv0.trans ht.1))
    have home := db w (hv0.trans hw.1) hw.2.le
    rw [hw',abs_div,abs_of_pos (sub_pos.mpr hvr)] at home
    have hbd := (div_le_iff₀ (sub_pos.mpr hvr)).mp home
    have htri := abs_add_le (F r-F v) (F v)
    rw [sub_add_cancel] at htri
    nlinarith only [htri,hbd,hfv,mul_nonneg hM hv0.le]
  have h1 : |deriv T r| ≤ 2*C*r/(1+r^2) := by
    dsimp [F,M] at est
    rw [abs_mul,abs_of_nonneg (sq_nonneg _)] at est
    have e : 2*C*r^2/(1+r^2)*r = r^2*(2*C*r/(1+r^2)) := by ring
    rw [e] at est
    exact (mul_le_mul_iff_right₀ (sq_pos_of_pos hr)).mp est
  refine ⟨h1,?_⟩
  have htri := abs_sub (deriv (deriv T) r+2/r*deriv T r) (2/r*deriv T r)
  rw [add_sub_cancel_right,abs_mul,abs_of_pos (show 0 < 2/r by positivity)] at htri
  have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 2/r by positivity)
  have e : (2/r)*(2*C*r/(1+r^2))=4*C/(1+r^2) := by field_simp; ring
  rw [e] at h2
  exact (htri.trans (add_le_add (lap r hr) h2)).trans_eq (by ring)

#print axioms regular_radial_derivatives
end HBL.TypeIIDynamicSelection.QuadraticRadialDerivative
