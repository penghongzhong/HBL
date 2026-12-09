import HBL.TypeIIDynamicSelection.GalerkinSingleMesh
import HBL.TypeIIDynamicSelection.WeightedHartreeHorizon

/-! Only one mesh per finite orbit is needed for the multiscale compactness
passage. The compact time estimates may also vary with the time interval. -/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ENNReal
namespace HBL.TypeIIDynamicSelection.SingleMeshExtraction
open TerminalMassRigidity GalerkinRadialDifferences GalerkinSingleMesh WeightedHartreeHorizon

theorem coarse_sample_power {j k : ℕ} (hj : j≤k) (q : RayL2) :
    (sampledSixth q j)^(1/3:ℝ) ≤ 4*(sampledSixth q (master k))^(1/3:ℝ) := by
  have scalar : (64:ℝ≥0∞)^(1/3:ℝ)=4 := by
    rw [show (64:ℝ≥0∞)=4^(3:ℕ) by norm_num,←ENNReal.rpow_natCast,←ENNReal.rpow_mul]
    norm_num
  have h := ENNReal.rpow_le_rpow (sampledSixth_le_master q hj) (show (0:ℝ)≤1/3 by norm_num)
  simpa only [ENNReal.mul_rpow_of_nonneg _ _ (show (0:ℝ)≤1/3 by norm_num),scalar] using h

def compactMaster (A : ℕ→ℝ→RayL2) (a T : ℝ) : Prop :=
  ∀ s t : ℝ, a<s → s<t → t<T → ∃ B : ℝ≥0∞, B<⊤ ∧ ∀ᶠ k : ℕ in atTop,
    (∫⁻ x in Icc s t, (sampledSixth (A k x) (master k))^(1/3:ℝ))≤B

theorem sampledBound_of_compact_master {A : ℕ→ℝ→RayL2} {a T : ℝ} (rows : compactMaster A a T) :
    sampledBound A a T := by
  intro s t ha hst ht
  obtain ⟨B,fin,ok⟩ := rows s t ha hst ht
  refine ⟨4*B,ENNReal.mul_lt_top (by norm_num) fin,?_⟩
  intro j
  filter_upwards [ok,eventually_ge_atTop j] with k hk hj
  calc (∫⁻ x in Icc s t, (sampledSixth (A k x) j)^(1/3:ℝ))
       ≤ ∫⁻ x in Icc s t, 4*(sampledSixth (A k x) (master k))^(1/3:ℝ) :=
          lintegral_mono (fun x => coarse_sample_power hj (A k x))
    _ = 4*∫⁻x in Icc s t, (sampledSixth (A k x) (master k))^(1/3:ℝ) :=
          lintegral_const_mul' _ _ (by norm_num)
    _ ≤ 4*B := mul_le_mul_of_nonneg_left hk (by norm_num)

def masterCheck (A : ℝ→RayL2) (T h : ℝ) (k : ℕ) : Prop :=
  (∫⁻ t in Icc (T-h) T, weight T t*(sampledSixth (A t) (master k))^(1/3:ℝ))≤1

theorem compact_master_of_checks {A : ℕ→ℝ→RayL2} {T h : ℝ}
    (rows : ∀ k, masterCheck (A k) T h k) : compactMaster A (T-h) T := by
  intro a b ha _ hb
  let w := weight T b
  have wp : w≠0 := (ENNReal.ofReal_pos.mpr (pow_pos (sub_pos.mpr hb) 4)).ne'
  have wf : w≠⊤ := ENNReal.ofReal_ne_top
  refine ⟨w⁻¹,lt_top_iff_ne_top.mpr (ENNReal.inv_ne_top.mpr wp),Eventually.of_forall ?_⟩
  intro k
  let f := fun t => (sampledSixth (A k t) (master k))^(1/3:ℝ)
  have win : Icc a b ⊆ Icc (T-h) T := Icc_subset_Icc ha.le hb.le
  have bd : w*(∫⁻t in Icc a b, f t) ≤ 1 := by
    rw [←lintegral_const_mul' _ _ wf]
    apply le_trans _ (rows k)
    apply le_trans _ (lintegral_mono_set (f:=fun t => weight T t*f t) win)
    apply setLIntegral_mono' measurableSet_Icc
    intro t ht
    have hw : w≤weight T t := ENNReal.ofReal_le_ofReal (pow_le_pow_left₀
      (sub_nonneg.mpr hb.le) (sub_le_sub_left ht.2 T) 4)
    exact mul_le_mul_of_nonneg_right hw (show 0≤f t from bot_le)
  have z := mul_le_mul_of_nonneg_left bd (show 0≤w⁻¹ from bot_le)
  simpa only [←mul_assoc,ENNReal.inv_mul_cancel wp wf,one_mul,mul_one] using z

theorem sampledBound_of_master_checks {A : ℕ→ℝ→RayL2} {T h : ℝ}
    (rows : ∀ k, masterCheck (A k) T h k) : sampledBound A (T-h) T :=
  sampledBound_of_compact_master (compact_master_of_checks rows)

#print axioms coarse_sample_power
#print axioms sampledBound_of_compact_master
#print axioms compact_master_of_checks
#print axioms sampledBound_of_master_checks
end HBL.TypeIIDynamicSelection.SingleMeshExtraction
