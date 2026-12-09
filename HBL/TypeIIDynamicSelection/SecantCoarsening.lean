import Mathlib.Analysis.Convex.Mul
import Mathlib.Analysis.Convex.Jensen
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.MeasureTheory.Group.LIntegral
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic

/-! Telescoping and Jensen control the weighted sixth moment of a coarse
radial secant by one finer commensurable mesh, independently of the ratio. -/
noncomputable section
open Set Filter MeasureTheory Finset
open scoped Topology ENNReal
namespace HBL.TypeIIDynamicSelection.SecantCoarsening

def secant (f : ℝ→ℂ) (h x : ℝ) : ℂ := (f (x+h)-f x)/(h:ℂ)

theorem telescope (f : ℝ→ℂ) (δ x : ℝ) (m : ℕ) :
    ∑ i ∈ range m, (f (x+(i:ℝ)*δ+δ)-f (x+(i:ℝ)*δ)) =
      f (x+(m:ℝ)*δ)-f x := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ,ih]
    push_cast
    rw [add_mul,one_mul,←add_assoc]
    abel

theorem secant_as_average (f : ℝ→ℂ) {δ x : ℝ} (m : ℕ) :
    secant f ((m:ℝ)*δ) x = ((m:ℂ)⁻¹)* ∑ i ∈ range m, secant f δ (x+(i:ℝ)*δ) := by
  simp only [secant,←sum_div,telescope]
  push_cast
  ring

theorem sixth_of_average {m : ℕ} (hm : 0<m) (v : ℕ→ℂ) :
    ‖((m:ℂ)⁻¹)*∑ i ∈ range m, v i‖^6 ≤
      ((m:ℝ)⁻¹)*∑ i ∈ range m, ‖v i‖^6 := by
  have hmr : 0<(m:ℝ) := by exact_mod_cast hm
  have J := (convexOn_pow (𝕜:=ℝ) 6).map_sum_le (w:=fun _ : ℕ => (m:ℝ)⁻¹)
    (t:=range m) (p:=fun i => ‖v i‖) (fun _ _ => (inv_pos.mpr hmr).le)
    (by simp [hm.ne']) (fun i _ => norm_nonneg (v i))
  simp only [smul_eq_mul,←Finset.mul_sum] at J
  apply le_trans _ J
  apply pow_le_pow_left₀ (norm_nonneg _)
  rw [norm_mul,norm_inv,Complex.norm_natCast]
  exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr hmr.le)

def row (f : ℝ→ℂ) (h a b : ℝ) (x : ℝ) : ℝ≥0∞ :=
  (Icc a b).indicator (fun y => ENNReal.ofReal (y^2*‖secant f h y‖^6)) x

def cost (f : ℝ→ℂ) (h a b : ℝ) : ℝ≥0∞ := ∫⁻ x, row f h a b x

theorem row_measurable {f : ℝ→ℂ} (hf : Measurable f) (h a b : ℝ) : Measurable (row f h a b) := by
  apply Measurable.indicator _ measurableSet_Icc
  unfold secant
  fun_prop

theorem cost_coarsens {f : ℝ→ℂ} (hf : Measurable f) {δ a b A B : ℝ} {m : ℕ}
    (hm : 0<m) (hδ : 0<δ) (ha : 0≤a) (hA : A≤a) (hB : b+(m:ℝ)*δ≤B) :
    cost f ((m:ℝ)*δ) a b ≤ cost f δ A B := by
  let v := fun (i : ℕ) (x : ℝ) => secant f δ (x+(i:ℝ)*δ)
  let R := fun (i : ℕ) (x : ℝ) => row f δ A B (x+(i:ℝ)*δ)
  have hmr : 0<(m:ℝ) := by exact_mod_cast hm
  let z := ENNReal.ofReal ((m:ℝ)⁻¹)
  have pm (x : ℝ) : row f ((m:ℝ)*δ) a b x ≤ z*∑ i ∈ range m, R i x := by
    by_cases hx : x∈Icc a b
    · have dx := ha.trans hx.1
      have mem {i : ℕ} (hi : i∈range m) : x+(i:ℝ)*δ∈Icc A B := by
        have hc : (i:ℝ)≤m := by exact_mod_cast (mem_range.mp hi).le
        exact ⟨(hA.trans hx.1).trans (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) hδ.le)),
          (add_le_add hx.2 (mul_le_mul_of_nonneg_right hc hδ.le)).trans hB⟩
      have bnd : x^2*‖secant f ((m:ℝ)*δ) x‖^6 ≤
          (m:ℝ)⁻¹ * ∑ i ∈ range m, (x+(i:ℝ)*δ)^2 * ‖v i x‖^6 := by
        rw [secant_as_average]
        have h := mul_le_mul_of_nonneg_left (sixth_of_average hm (fun i => v i x)) (sq_nonneg x)
        apply h.trans
        rw [←mul_assoc,mul_comm (x^2), mul_assoc,Finset.mul_sum]
        apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hmr.le)
        apply sum_le_sum
        intro i _
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ dx (le_add_of_nonneg_right
          (mul_nonneg (Nat.cast_nonneg i) hδ.le)) 2) (by positivity)
      change (Icc a b).indicator _ x ≤ _
      rw [indicator_of_mem hx]
      apply (ENNReal.ofReal_le_ofReal bnd).trans_eq
      rw [ENNReal.ofReal_mul (inv_nonneg.mpr hmr.le),ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity)]
      congr 1
      apply sum_congr rfl
      intro i hi
      simp only [R,row,indicator_of_mem (mem hi),v]
    · simp only [row,indicator_of_notMem hx,zero_le]
  have meas (i : ℕ) : Measurable (R i) :=
    (row_measurable hf _ _ _).comp (measurable_id.add_const _)
  have shift (i : ℕ) : (∫⁻ x, R i x)=cost f δ A B :=
    lintegral_add_right_eq_self (row f δ A B) _
  apply (lintegral_mono pm).trans_eq
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,lintegral_finsetSum _ (fun i _ => meas i)]
  simp_rw [shift]
  simp only [sum_const,card_range,nsmul_eq_mul,←mul_assoc]
  have cancel : z*(m:ℝ≥0∞)=1 := by
    rw [←ENNReal.ofReal_natCast,←ENNReal.ofReal_mul (inv_nonneg.mpr hmr.le),inv_mul_cancel₀ hmr.ne',
      ENNReal.ofReal_one]
  rw [cancel,one_mul]

#print axioms cost_coarsens
end HBL.TypeIIDynamicSelection.SecantCoarsening
