import HBL.TypeIIDynamicSelection.QuadraticCoreTaylor
import HBL.TypeIIDynamicSelection.QuadraticCenteredGradient

/-! The difference of the actual complex quartic densities, after removing
the pure real change, is localized on the support of the real correction.
The resulting physical central moment and spatial derivative retain an
extra quadratic imaginary factor. -/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace HBL.TypeIIDynamicSelection.QuadraticMixedMoment
open HBL.Modulation.Monopole HBL.Modulation.AffineTail
open HBL.TypeIIDynamicSelection.QuadraticCentralPotential (centralMoment c)
open HBL.TypeIIDynamicSelection.QuadraticCenteredGradient
open HBL.TypeIIDynamicSelection.QuadraticCorePotential (decay)
open HBL.TypeIIDynamicSelection.QuadraticCoreTaylor
open HBL.TypeIIDynamicSelection.QuadraticPhysicalDensity (firstOrder)

def pair (G Y : ℝ → ℝ) (r : ℝ) : ℂ := ⟨G r,Y r⟩
def mixed (G J Y : ℝ → ℝ) (r : ℝ) :=
  ‖pair (G+J) Y r‖^4 - ‖pair G Y r‖^4 - ((G r+J r)^4-(G r)^4)

theorem mixed_eq (G J Y : ℝ → ℝ) :
    mixed G J Y = k 2*J*(k 2*G+J)*Y^2 := by
  have h (v : ℂ) : ‖v‖^4 = (v.re*v.re+v.im*v.im)^2 := by
    rw [show ‖v‖^4 = (‖v‖^2)^2 by ring,Complex.sq_norm,Complex.normSq_apply]
  funext r
  simp only [mixed,h,pair,k,Pi.pow_apply,Pi.mul_apply,Pi.add_apply]
  ring

/-- Integrating a bounded compact radial density gives its true central moment. -/
theorem compact_moment {f : ℝ → ℝ} {B R : ℝ} (hR : 0 ≤ R) (mf : Measurable f)
    (hb : ∀ y, 0<y → y≤R → |f y| ≤ B) (off : ∀ y, R<y → f y = 0) :
    IntegrableOn f (Ioi 0) ∧ |centralMoment f| ≤ 2*|c| *B*R := by
  let D := Ioc (0:ℝ) R
  have iB : IntegrableOn (fun _ : ℝ => B) D := integrableOn_const (by simp [D])
  have iN : ∀ᵐ y ∂volume.restrict D, ‖f y‖ ≤ B := by
    filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioc (a:=(0:ℝ)) (b:=R))] with y hy
    exact hb y hy.1 hy.2
  have iF := iB.mono' mf.aestronglyMeasurable iN
  have e : f =ᵐ[volume.restrict (Ioi 0)] D.indicator f := by
    filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioi (a:=(0:ℝ)))] with y hy
    by_cases hs : y ≤ R
    · exact (indicator_of_mem (show y∈D from ⟨hy,hs⟩) f).symm
    · rw [indicator_of_notMem (show y∉D from fun h => hs h.2),off y (lt_of_not_ge hs)]
  have sub : D ⊆ Ioi 0 := fun _ h => h.1
  have q := (norm_integral_le_integral_norm f (μ:=volume.restrict D)).trans (integral_mono_ae iF.norm iB iN)
  have val : (∫ _ in D, B) = R*B := by simp [D,measureReal_def,Real.volume_Ioc,hR]
  rw [val,Real.norm_eq_abs] at q
  refine ⟨(((integrable_indicator_iff measurableSet_Ioc).2 iF).integrableOn.congr e.symm),?_⟩
  rw [centralMoment,integral_congr_ae e,integral_indicator measurableSet_Ioc,
    Measure.restrict_restrict measurableSet_Ioc,inter_eq_left.mpr sub,abs_mul,abs_mul]
  exact (mul_le_mul_of_nonneg_left q (mul_nonneg (abs_nonneg _) (abs_nonneg _))).trans_eq
    (by rw [abs_of_nonneg (by norm_num : (0:ℝ)≤2)]; ring)

/-- Densities come from one common real and imaginary pair. The central size is
O(|m| b² R²), the actual radial derivative is O(|m| b² R). -/
theorem true_mixed_moment (G J Y : ℝ → ℝ) {C m b R r : ℝ} (hC : 0 ≤ C)
    (hR : 0 < R) (hr : 0 < r) (hm : |m| *(1+R) ≤ 1)
    (mG : Measurable G) (mJ : Measurable J) (mY : Measurable Y)
    (hb : ∀ y, 0 < y → y ≤ R → Bound y G (C*decay y) ∧ Bound y J (C*|m|) ∧
      Bound y Y (b*(1+y))) (hoff : ∀ y, R<y → J y=0) :
    let M := 6*C^2*|m| *b^2*(1+R)
    let f := mixed G J Y
    (∀ z, 0<z → rowIntegrable z f) ∧ IntegrableOn f (Ioi 0) ∧ |centralMoment f| ≤ 2*|c| *M*R ∧
    DifferentiableAt ℝ (radialHartreePotential f) r ∧
    |radialHartreePotential f r-centralMoment f| ≤ gradConstant*M*r ∧
    |deriv (radialHartreePotential f) r| ≤ gradConstant*M := by
  dsimp only
  let M := 6*C^2*|m| *b^2*(1+R)
  have nn : 0 ≤ M := by dsimp [M]; positivity
  have off (y : ℝ) (hy : R<y) : mixed G J Y y = 0 := by simp [mixed_eq,k,hoff y hy]
  have mf : Measurable (mixed G J Y) := by
    rw [mixed_eq]; change Measurable (fun y => 2*J y*(2*G y+J y)*Y y^2); fun_prop
  have jet (y : ℝ) (hy : 0<y) : Bound y (mixed G J Y) M := by
    by_cases h : y ≤ R
    · obtain ⟨g,j,z⟩ := hb y hy h
      have small : |m| ≤ decay y := by
        apply (le_div_iff₀ (by positivity : 0<1+y)).2
        nlinarith only [hm,mul_le_mul_of_nonneg_left h (abs_nonneg m)]
      have jj := j.change (mul_le_mul_of_nonneg_left small hC)
      have bg := (((Bnat y 2).mul g).add jj).change
        (show (2:ℕ)*(C*decay y)+C*decay y ≤ 3*C*decay y by push_cast; ring_nf; rfl)
      rw [mixed_eq]
      apply ((((Bnat y 2).mul j).mul bg).mul (z.pow 2)).change
      have s : ((2:ℕ)*(C*|m|)*(3*C*decay y))*(b*(1+y))^2 =
          6*C^2*|m| *b^2*(1+y) := by
        unfold decay; field_simp [show 1+y ≠ 0 by linarith]; ring
      rw [s]
      exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    · have e : mixed G J Y =ᶠ[𝓝 y] (fun _ => 0) := by
        filter_upwards [Ioi_mem_nhds (lt_of_not_ge h)] with x hx using off x hx
      refine ⟨(differentiableAt_const _).congr_of_eventuallyEq e,?_⟩
      simpa [firstOrder,e.eq_of_nhds,e.deriv_eq] using nn
  obtain ⟨i,cen⟩ := compact_moment hR.le mf
    (fun y hy _ => (le_add_of_nonneg_right (abs_nonneg _)).trans (jet y hy).bound) off
  have rows (z : ℝ) (hz : 0<z) : rowIntegrable z (mixed G J Y) := row_of_bounded_integrable hz mf i
    (fun y hy => (le_add_of_nonneg_right (abs_nonneg _)).trans (jet y hy).bound)
  exact ⟨rows,i,cen,true_centered_gradient hr mf i (fun y hy => (jet y hy).smooth)
    (fun y hy => (jet y hy).bound)⟩

#print axioms true_mixed_moment
end HBL.TypeIIDynamicSelection.QuadraticMixedMoment
