import HBL.TypeIIDynamicSelection.SecantCoarsening
import HBL.TypeIIDynamicSelection.GalerkinRadialDifferences
import Mathlib.Data.Nat.Factorial.Basic

/-! Each canonical Galerkin field needs only one spatial mesh at its own
stage. The coarser physical slopes follow by telescoping, without energy
loss depending on the number of small intervals. -/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ENNReal
namespace HBL.TypeIIDynamicSelection.GalerkinSingleMesh
open TerminalMassRigidity QuadraticTypeII QuadraticWeakLimit GalerkinRadialDifferences SecantCoarsening

private def sampleRow (q : RayL2) (k : ℕ) (r : ℝ) : ℝ≥0∞ :=
  (annulus k).indicator (fun y => ENNReal.ofReal (y^2*‖slopeSample q k y‖^6)) r

private theorem full_sample (q : RayL2) (k : ℕ) : sampledSixth q k = ∫⁻ x, sampleRow q k x := by
  change (∫⁻ x in Ioi (0:ℝ), sampleRow q k x)=_
  rw [←lintegral_indicator measurableSet_Ioi]
  apply lintegral_congr
  intro r
  by_cases h : r∈Ioi (0:ℝ)
  · rw [indicator_of_mem h]
  · have ha : r∉annulus k := fun hr => h ((by unfold mesh; positivity : 0<mesh k).trans_le hr.1)
    rw [indicator_of_notMem h]
    exact (indicator_of_notMem ha _).symm

theorem slope_secant (q : RayL2) (k : ℕ) {r : ℝ} (hr : 0<r) :
    slopeSample q k r=(((r+mesh k)/r:ℝ):ℂ)*secant (rayField q) (mesh k) r := by
  have hh : 0<mesh k := by unfold mesh; positivity
  have hr' : (r:ℂ)≠0 := Complex.ofReal_ne_zero.mpr hr.ne'
  have hh' : ((mesh k:ℝ):ℂ)≠0 := Complex.ofReal_ne_zero.mpr hh.ne'
  have F (x : ℝ) (hx : 0<x) : energyPrimitive q x=rayField q x*(x:ℂ) :=
    (div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr hx.ne')).symm
  unfold slopeSample secant
  rw [F (r+mesh k) (add_pos hr hh), F r hr,Complex.real_smul]
  push_cast
  field_simp [hr',hh']
  ring

private theorem norms (q : RayL2) (k : ℕ) {r : ℝ} (hr : r∈annulus k) :
    ‖secant (rayField q) (mesh k) r‖ ≤ ‖slopeSample q k r‖ ∧
    ‖slopeSample q k r‖ ≤ 2*‖secant (rayField q) (mesh k) r‖ := by
  have hh : 0<mesh k := by unfold mesh; positivity
  have rp := hh.trans_le hr.1
  have L : 1≤(r+mesh k)/r := (le_div_iff₀ rp).mpr (by linarith)
  have U : (r+mesh k)/r≤2 := (div_le_iff₀ rp).mpr (by linarith [hr.1])
  rw [slope_secant q k rp,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (zero_le_one.trans L)]
  exact ⟨(one_mul _).symm.trans_le (mul_le_mul_of_nonneg_right L (norm_nonneg _)),
    mul_le_mul_of_nonneg_right U (norm_nonneg _)⟩

private theorem compare_cost (q : RayL2) (k : ℕ) :
    cost (rayField q) (mesh k) (mesh k) ((k:ℝ)+1) ≤ sampledSixth q k ∧
    sampledSixth q k ≤ 64*cost (rayField q) (mesh k) (mesh k) ((k:ℝ)+1) := by
  let g := row (rayField q) (mesh k) (mesh k) ((k:ℝ)+1)
  have each (r : ℝ) : g r≤sampleRow q k r ∧ sampleRow q k r≤64*g r := by
    change (annulus k).indicator _ r ≤ (annulus k).indicator _ r ∧
      (annulus k).indicator _ r≤64*(annulus k).indicator _ r
    by_cases h : r∈annulus k
    · simp only [indicator_of_mem h]
      have N := norms q k h
      refine ⟨ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg _) N.1 6) (sq_nonneg _)),?_⟩
      have hx : (r^2*‖slopeSample q k r‖^6)≤64*(r^2*‖secant (rayField q) (mesh k) r‖^6) := by
        apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) N.2 6) (sq_nonneg _)).trans_eq
        ring
      simpa only [ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤64),ENNReal.ofReal_ofNat] using ENNReal.ofReal_le_ofReal hx
    · simp only [indicator_of_notMem h,mul_zero,le_rfl,and_self]
  rw [full_sample]
  constructor
  · exact lintegral_mono fun r => (each r).1
  · apply (lintegral_mono fun r => (each r).2).trans_eq
    exact lintegral_const_mul' _ _ (by norm_num)

def master (k : ℕ) := (k+2).factorial-1

theorem sampledSixth_le_master (q : RayL2) {j k : ℕ} (hj : j≤k) :
    sampledSixth q j ≤ 64*sampledSixth q (master k) := by
  let N := (k+2).factorial
  let D := j+1
  have hd : 0<D := Nat.succ_pos _
  have hn : 0<N := Nat.factorial_pos _
  have sn : master k + 1=N := Nat.sub_add_cancel hn
  have width : (master k:ℝ)+1=(N:ℝ) := by exact_mod_cast sn
  obtain ⟨m,hm⟩ := Nat.dvd_factorial hd (show D≤k+2 by dsimp [D]; omega)
  have mp : 0<m := by
    by_contra! bad
    have mz : m=0 := Nat.eq_zero_of_le_zero bad
    rw [mz,Nat.mul_zero] at hm
    exact hn.ne' hm
  have dm : ((N:ℕ):ℝ)=(D:ℝ)*(m:ℝ) := by exact_mod_cast hm
  have fmesh : mesh (master k)=1/(N:ℝ) := by unfold mesh; rw [width]
  have ds : 0<mesh (master k) := by unfold mesh; positivity
  have dc : 0<(D:ℝ) := by exact_mod_cast hd
  have mc : 0<(m:ℝ) := by exact_mod_cast mp
  have split : mesh j = (m:ℝ)*mesh (master k) := by
    rw [fmesh]
    change 1/((j:ℝ)+1) = _
    have dcast : (j:ℝ)+1=(D:ℝ) := by simp [D]
    rw [dcast,dm]
    field_simp [dc.ne',mc.ne']
  have wj : mesh j≤1 := (div_le_one (by positivity : 0<(j:ℝ)+1)).mpr (by linarith only [Nat.cast_nonneg (α:=ℝ) j])
  have end₁ : (j:ℝ)+1+mesh j≤(master k:ℝ)+1 := by
    rw [width]
    have big : j+2≤N := (Nat.add_le_add_right hj 2).trans (Nat.self_le_factorial _)
    have realbig : (j:ℝ)+2≤(N:ℝ) := by exact_mod_cast big
    linarith
  have left : mesh (master k)≤mesh j := by
    rw [split]
    apply le_mul_of_one_le_left ds.le
    exact_mod_cast mp
  have c : cost (rayField q) (mesh j) (mesh j) ((j:ℝ)+1) ≤
      cost (rayField q) (mesh (master k)) (mesh (master k)) ((master k:ℝ)+1) := by
    have mf : Measurable (rayField q) := (continuous_primitive q).measurable.div Complex.continuous_ofReal.measurable
    simpa only [←split] using (cost_coarsens (f:=rayField q) mf (δ:=mesh (master k))
      (a:=mesh j) (b:=(j:ℝ)+1) (A:=mesh (master k)) (B:=(master k:ℝ)+1) mp ds
      (ds.le.trans left) left (by simpa only [←split] using end₁))
  exact (compare_cost q j).2.trans (mul_le_mul_of_nonneg_left
    (c.trans (compare_cost q (master k)).1) (by norm_num))

#print axioms slope_secant
#print axioms sampledSixth_le_master
end HBL.TypeIIDynamicSelection.GalerkinSingleMesh
