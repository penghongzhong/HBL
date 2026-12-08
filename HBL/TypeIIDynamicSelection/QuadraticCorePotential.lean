import HBL.TypeIIDynamicSelection.RadialWeakNonlinearity
import HBL.TypeIIDynamicSelection.QuadraticPotentialJet
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! Logarithmic bound for the Taylor remainder of the physical Hartree
potential of the matched core. The radial derivative is taken on the
true integral, including the singular diagonal. -/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace HBL.TypeIIDynamicSelection.QuadraticCorePotential
open HBL.Modulation.Monopole HBL.Modulation.AffineTail
open HBL.TypeIIDynamicSelection.RadialWeakNonlinearity
open HBL.TypeIIDynamicSelection.QuadraticPotentialJet

def decay (r : ℝ) := 1/(1+r)
def window (R y : ℝ) := (Ioc (0:ℝ) R).indicator decay y
def logConstant (R : ℝ) := |2*Real.pi*hartreeKappa| *(2*rowMass+4*Real.log (1+R))
private abbrev μ : Measure ℝ := volume.restrict (Ioi 0)

private theorem window_int {R : ℝ} (hR : 0 ≤ R) :
    Integrable (window R) μ ∧ (∫ y, window R y ∂μ) = Real.log (1+R) := by
  have hc : ContinuousOn decay (Icc 0 R) := by
    apply continuousOn_const.div (continuousOn_const.add continuousOn_id)
    intro y hy
    change 1+y ≠ 0
    linarith [hy.1]
  have i : IntegrableOn decay (Icc 0 R) := hc.integrableOn_compact isCompact_Icc
  have iw : IntegrableOn decay (Ioc 0 R) := i.mono_set Ioc_subset_Icc_self
  have hF (x : ℝ) (hx : x ∈ uIcc 0 R) : HasDerivAt (fun t : ℝ => Real.log (1+t)) (decay x) x := by
    rw [uIcc_of_le hR] at hx
    simpa only [decay,id_eq] using ((hasDerivAt_id x).const_add 1).log (by linarith [hx.1] : 1+x ≠ 0)
  refine ⟨((integrable_indicator_iff measurableSet_Ioc).2 iw).integrableOn,?_⟩
  unfold window
  rw [show (∫ x in Ioi (0:ℝ), (Ioc 0 R).indicator decay x) = ∫ x in Ioc 0 R, decay x by
    rw [integral_indicator measurableSet_Ioc,Measure.restrict_restrict measurableSet_Ioc,
      inter_eq_left.mpr (show Ioc (0:ℝ) R ⊆ Ioi 0 from fun _ h => h.1)]]
  rw [← intervalIntegral.integral_of_le hR,
    intervalIntegral.integral_eq_sub_of_hasDerivAt hF ((intervalIntegrable_iff_integrableOn_Ioc_of_le hR).2 iw)]
  simp

theorem log_row {R r A : ℝ} {f : ℝ → ℝ} (hR : 0 ≤ R) (hr : 0 < r) (hA : 0 ≤ A)
    (mf : Measurable f) (hb : ∀ y, 0 < y → |f y| ≤ A*window R y) :
    IntegrableOn (fun y => y*hartreeRadialLog r y*f y) (Ioi 0) ∧
    |radialHartreePotential f r| ≤ A*logConstant R := by
  let g := fun y => (y/r)*hartreeRadialLog r y*f y
  let B := fun y => A*(2*row r y+4*window R y)
  obtain ⟨iw,ew⟩ := window_int hR
  obtain ⟨ir,er⟩ := row_integrable_mass hr
  have iB : Integrable B μ := ((ir.const_mul 2).add (iw.const_mul 4)).const_mul A
  have bound : ∀ᵐ y ∂μ, ‖g y‖ ≤ B y := by
    filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioi (a:=(0:ℝ)))] with y hy
    change 0 < y at hy
    have L := hartreeRadialLog_nonneg _ _ hr hy
    have nn : 0 ≤ row r y := div_nonneg L hy.le
    have wn : 0 ≤ window R y := by
      unfold window
      by_cases h : y ∈ Ioc (0:ℝ) R
      · rw [indicator_of_mem h]; unfold decay; positivity
      · rw [indicator_of_notMem h]
    have h := hb y hy
    dsimp only [g,B]
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (mul_nonneg (div_nonneg hy.le hr.le) L)]
    by_cases ht : y ≤ 2*r
    · have fw : y*|f y| ≤ A := by
        by_cases hm : y ∈ Ioc (0:ℝ) R
        · rw [window,indicator_of_mem hm,decay] at h
          have hh : |f y| *(1+y) ≤ A := (le_div_iff₀ (by positivity : 0<1+y)).mp (by simpa only [mul_one_div] using h)
          linarith [abs_nonneg (f y)]
        · rw [window,indicator_of_notMem hm,mul_zero] at h
          rw [le_antisymm h (abs_nonneg _),mul_zero]; exact hA
      have h2 : y^2*|f y|/r ≤ 2*A := by
        apply (div_le_iff₀ hr).2
        nlinarith only [mul_le_mul_of_nonneg_left fw hy.le,mul_le_mul_of_nonneg_right ht hA]
      rw [show y/r*hartreeRadialLog r y*|f y| = y^2*|f y|/r*row r y by unfold row; field_simp]
      nlinarith only [mul_le_mul_of_nonneg_right h2 nn,mul_nonneg hA wn]
    · have k := (radialLog_far_inv_bound r y hr (le_of_not_ge ht)).2
      have j : y/r*hartreeRadialLog r y ≤ 4 :=
        (mul_le_mul_of_nonneg_left k (div_nonneg hy.le hr.le)).trans_eq (by field_simp)
      nlinarith only [mul_le_mul_of_nonneg_right j (abs_nonneg (f y)),h,mul_nonneg hA nn]
  have m : Measurable g := by dsimp [g,hartreeRadialLog]; fun_prop
  have ig := iB.mono' m.aestronglyMeasurable bound
  have ex : (fun y => y*hartreeRadialLog r y*f y) = fun y => r*g y := by funext y; dsimp [g]; field_simp
  refine ⟨ex ▸ ig.const_mul r,?_⟩
  have h := (norm_integral_le_integral_norm g (μ:=μ)).trans (integral_mono_ae ig.norm iB bound)
  dsimp only [B] at h
  rw [integral_const_mul,integral_add (ir.const_mul 2) (iw.const_mul 4),integral_const_mul,
    integral_const_mul,er,ew,Real.norm_eq_abs] at h
  unfold radialHartreePotential
  rw [ex,integral_const_mul,← mul_assoc,div_mul_cancel₀ _ hr.ne',abs_mul]
  dsimp [logConstant,rowMass]
  exact (mul_le_mul_of_nonneg_left h (abs_nonneg _)).trans_eq (by ring)

theorem cutoff_log_potential_jet {R A r : ℝ} {f : ℝ → ℝ} (hR : 0 ≤ R) (hA : 0 ≤ A)
    (hr : 0 < r) (mf : Measurable f) (df : ∀ y, 0 < y → DifferentiableAt ℝ f y)
    (hf : ∀ y, 0 < y → |f y|+|y*deriv f y| ≤ A*window R y) :
    DifferentiableAt ℝ (radialHartreePotential f) r ∧
    |radialHartreePotential f r| ≤ A*logConstant R ∧
    |r*deriv (radialHartreePotential f) r| ≤ A*logConstant R := by
  let g := fun y => f y+y*deriv f y
  have he (y : ℝ) (hy : 0 < y) : window R y ≤ (1+R^2)^2*envelope 1 y := by
    have hp : 0 ≤ envelope 1 y := by unfold envelope densityProfile; positivity
    by_cases hx : y ∈ Ioc (0:ℝ) R
    · rw [window,indicator_of_mem hx]
      have h1 : decay y ≤ 1 := by unfold decay; apply (div_le_one (by positivity)).2; linarith
      apply h1.trans
      have H : (1+y^2)^2 ≤ (1+R^2)^2 := pow_le_pow_left₀ (by positivity) (by linarith [pow_le_pow_left₀ hy.le hx.2 2]) 2
      have h2 : 1 ≤ (1+R^2)^2*(1/(1+y^2)^2) := by rw [mul_one_div]; exact (one_le_div (by positivity)).2 H
      simp only [envelope,densityProfile,one_pow,one_mul,mul_add]
      linarith
    · rw [window,indicator_of_notMem hx]; positivity
  have hj := (true_potential_jet (by norm_num : (0:ℝ)<1) mf df (A:=A*(1+R^2)^2) (fun y hy =>
    (hf y hy).trans ((mul_le_mul_of_nonneg_left (he y hy) hA).trans_eq (by ring))) hr).1
  have hi := (log_row hR hr hA mf (fun y hy => (le_add_of_nonneg_right (abs_nonneg _)).trans (hf y hy))).2
  have mg : Measurable g := mf.add (measurable_id.mul (measurable_deriv f))
  have hg := (log_row hR hr hA mg (fun y hy => (abs_add_le _ _).trans (hf y hy))).2
  refine ⟨hj.differentiableAt,hi,?_⟩
  rw [hj.deriv,mul_comm r,div_mul_cancel₀ _ hr.ne']
  exact hg

#print axioms cutoff_log_potential_jet
end HBL.TypeIIDynamicSelection.QuadraticCorePotential
