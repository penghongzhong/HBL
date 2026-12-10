module
public import HBL.V7.Original47Assembly
import all HBL.V7.Original35Corrected

/-! Physical time and weighted forcing use the same clock. -/
@[expose] public section
noncomputable section
open Set Filter
open scoped Topology
namespace HBL.V7.Item47
open Item35 Item40 Original38 PhysicalReturn

def clock (T ν t : ℝ) := (T-t)^(-2*ν) / (2*ν)

theorem physical_clock {T t ν : ℝ} (hν : 1 < ν) (ht : t < T) :
    lam ν (clock T ν t) = (T-t)^(-(1/2+ν)) := by
  have h : 0 < 2*ν := by linarith
  have hp := sub_pos.mpr ht
  unfold lam clock exponent
  rw [mul_div_cancel₀ _ h.ne',← Real.rpow_mul hp.le]
  congr 1
  have hn : ν ≠ 0 := by linarith
  field_simp
  ring

theorem clock_limit {ν : ℝ} (hν : 1 < ν) (T : ℝ) :
    Tendsto (clock T ν) (𝓝[<] T) atTop := by
  have ht : Tendsto (fun t => T-t) (𝓝[<] T) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · have hi : Tendsto (fun t : ℝ => t) (𝓝[<] T) (𝓝 T) := tendsto_id.mono_left nhdsWithin_le_nhds
      simpa only [sub_self] using (tendsto_const_nhds (x := T)).sub hi
    · filter_upwards [self_mem_nhdsWithin] with t ht using sub_pos.mpr ht
  have h : 0 < (2*ν)⁻¹ := inv_pos.mpr (by linarith)
  have hp := (tendsto_rpow_neg_nhdsGT_zero (by linarith : -2*ν < 0)).comp ht
  unfold clock
  simpa only [div_eq_mul_inv,Function.comp_def] using hp.atTop_mul_const h

theorem whole_interval {ν : ℝ} (hν : 1 < ν) (S : ℝ) :
    ∃ T₀ : ℝ, 0 < T₀ ∧ ∀ T ∈ Ioo 0 T₀, ∀ t ∈ Ico 0 T, S ≤ clock T ν t := by
  have hi := (tendsto_rpow_neg_nhdsGT_zero (by linarith : -2*ν < 0)).atTop_mul_const
    (show 0 < (2*ν)⁻¹ from inv_pos.mpr (by linarith))
  obtain ⟨a,ha,h⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    (hi.eventually (eventually_ge_atTop S))
  refine ⟨a,ha,fun T hT t ht => ?_⟩
  have hx : T-t ∈ Ioo 0 a := ⟨sub_pos.mpr ht.2, (sub_le_self T ht.1).trans_lt hT.2⟩
  unfold clock
  rw [div_eq_mul_inv]
  exact h hx

theorem source_order {R : Field} {N m : ℝ} (h : Item45.errorBound R N)
    (hm : m+1 < N) :
    ∃ D : ℝ, 0 < D ∧ Tendsto (fun S : ℝ => D*S^(m+1-N)) atTop (𝓝 0) ∧
    ∀ S ≥ (1:ℝ), ∀ s ≥ S, s^(m+1)*xNorm (R s) ≤ D*S^(m+1-N) := by
  obtain ⟨D,hD,h⟩ := h
  have ht := tendsto_rpow_neg_atTop (sub_pos.mpr hm)
  refine ⟨D,hD,?_,?_⟩
  · simpa only [neg_sub,mul_zero] using ht.const_mul D
  intro S hS s hs
  have hp : 0 < S := lt_of_lt_of_le one_pos hS
  have hp' := hp.trans_le hs
  have hk : xNorm (R s) ≤ D*s^(-N) :=
    (le_add_of_nonneg_right (show 0 ≤ xNorm (timeJet R 1 s) from Real.sqrt_nonneg _)).trans
      (h s (hS.trans hs))
  calc
    _ ≤ s^(m+1)*(D*s^(-N)) := by gcongr
    _ = D*s^(m+1-N) := by rw [sub_eq_add_neg,Real.rpow_add hp' (m+1) (-N)];ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos hp hs (by linarith)) hD.le

#print axioms physical_clock
#print axioms clock_limit
#print axioms whole_interval
#print axioms source_order
end HBL.V7.Item47
