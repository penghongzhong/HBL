import HBL.TypeIIDynamicSelection.QuadraticWeakTube
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

noncomputable section
open Set Filter MeasureTheory
open scoped Topology InnerProductSpace ENNReal
namespace HBL.TypeIIDynamicSelection.QuadraticCriticalDilation
open HBL.TypeIIDynamicSelection.TerminalMassRigidity HBL.TypeIIDynamicSelection.QuadraticTypeII

private theorem dil_mem {l : ℝ} (hl : 0<l) (q : RayL2) :
    MemLp (fun x : ℝ => Real.sqrt l • q (l*x)) 2 volume := by
  have hm : MemLp (fun y => q y) 2 (Measure.map (fun x : ℝ => l*x) volume) := by
    rw [Real.map_volume_mul_left hl.ne']
    exact (Lp.memLp q).smul_measure ENNReal.ofReal_ne_top
  exact (hm.comp_of_map ((measurable_const.mul measurable_id).aemeasurable)).const_smul (Real.sqrt l)

/-- Energy coordinate of u(x) ↦ √l u(lx), on the positive ray with zero extension. -/
def dilate (l : ℝ) (hl : 0<l) (q : RayL2) : RayL2 := (dil_mem hl q).toLp _

theorem dilate_ae {l : ℝ} (hl : 0<l) (q : RayL2) :
    ⇑(dilate l hl q) =ᵐ[volume] (fun x => Real.sqrt l • q (l*x)) := (dil_mem hl q).coeFn_toLp

theorem dilate_isometry {l : ℝ} (hl : 0<l) (q : RayL2) : ‖dilate l hl q‖ = ‖q‖ := by
  have square (v : RayL2) : ‖v‖^2 = ∫ x, ‖v x‖^2 := by
    rw [← real_inner_self_eq_norm_sq,L2.inner_def]; simp only [real_inner_self_eq_norm_sq]
  apply le_antisymm <;> apply le_of_sq_le_sq _ (norm_nonneg _)
  all_goals
    rw [square,square]
    have he : (fun x => ‖dilate l hl q x‖^2) =ᵐ[volume] (fun x => l*‖q (l*x)‖^2) := by
      filter_upwards [dilate_ae hl q] with x hx
      rw [hx,norm_smul,Real.norm_of_nonneg (Real.sqrt_nonneg _),mul_pow,Real.sq_sqrt hl.le]
    rw [integral_congr_ae he,integral_const_mul,Measure.integral_comp_mul_left (fun x => ‖q x‖^2) l,
      abs_of_pos (inv_pos.mpr hl),smul_eq_mul,← mul_assoc,mul_inv_cancel₀ hl.ne',one_mul]

theorem dilate_positive {l : ℝ} (hl : 0<l) {q : RayL2} (pos : ∀ᵐ x : ℝ, x≤0 → q x=0) :
    ∀ᵐ r : ℝ, r≤0 → dilate l hl q r=0 := by
  have mp : Measure.QuasiMeasurePreserving (fun x : ℝ => l*x) volume volume :=
    ⟨measurable_const.mul measurable_id,by rw [Real.map_volume_mul_left hl.ne']; exact Measure.smul_absolutelyContinuous⟩
  filter_upwards [mp.tendsto_ae pos,dilate_ae hl q] with x hx he hn
  rw [he,hx (mul_nonpos_of_nonneg_of_nonpos hl.le hn),smul_zero]

theorem primitive_dilate {l r : ℝ} (hl : 0<l) (hr : 0≤r) (q : RayL2) :
    energyPrimitive (dilate l hl q) r = (Real.sqrt l)⁻¹ • energyPrimitive q (l*r) := by
  unfold energyPrimitive
  rw [← intervalIntegral.integral_of_le hr,← intervalIntegral.integral_of_le (mul_nonneg hl.le hr)]
  have he : (∫ x in (0:ℝ)..r, dilate l hl q x) = ∫ x in (0:ℝ)..r, Real.sqrt l • q (l*x) :=
    intervalIntegral.integral_congr_ae ((dilate_ae hl q).mono (fun _ h _ => h))
  rw [he,intervalIntegral.integral_smul,intervalIntegral.integral_comp_mul_left _ hl.ne',mul_zero,smul_smul]
  congr 1
  field_simp [hl.ne',(Real.sqrt_pos.mpr hl).ne']
  nlinarith only [Real.sq_sqrt hl.le]

theorem primitive_sub (q v : RayL2) (r : ℝ) :
    energyPrimitive (q-v) r = energyPrimitive q r - energyPrimitive v r := by
  have I (z : RayL2) : IntegrableOn (fun x => z x) (Ioc (0:ℝ) r) :=
    ((Lp.memLp z).locallyIntegrable (by norm_num)).integrableOn_isCompact isCompact_Icc |>.mono_set Ioc_subset_Icc_self
  unfold energyPrimitive
  rw [←integral_sub (I q) (I v)]
  exact integral_congr_ae (ae_restrict_of_ae (Lp.coeFn_sub q v))

theorem primitive_add (q v : RayL2) (r : ℝ) :
    energyPrimitive (q+v) r = energyPrimitive q r + energyPrimitive v r := by
  have h := primitive_sub (q+v) v r
  rw [add_sub_cancel_right,eq_sub_iff_add_eq] at h
  exact h.symm

#print axioms dilate_isometry
#print axioms primitive_dilate
end HBL.TypeIIDynamicSelection.QuadraticCriticalDilation
