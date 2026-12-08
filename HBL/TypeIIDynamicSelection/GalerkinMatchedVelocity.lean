import HBL.TypeIIDynamicSelection.QuadraticWeakCompactness
import HBL.TypeIIDynamicSelection.QuadraticGalerkinDefect
import HBL.TypeIIDynamicSelection.QuadraticRadiationCoordinate
import HBL.TypeIIDynamicSelection.QuadraticBubbleCoordinate
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-! A signed dynamical estimate for the physical Hartree generator on the
matched terminal profile. Its bound is independent of the inverse bubble scale. -/
noncomputable section
open Filter Set MeasureTheory
open scoped Topology ContDiff InnerProductSpace
namespace HBL.TypeIIDynamicSelection.GalerkinMatchedVelocity
open HBL.Modulation.Monopole HBL.Modulation.AffineTail
open TerminalMassRigidity QuadraticTypeII QuadraticWeakLimit QuadraticGalerkinTests QuadraticGalerkinDefect
open QuadraticCriticalDilation QuadraticBubbleCoordinate QuadraticRadiationCoordinate QuadraticTerminalRadiation

def P (b r : ℝ) := r^2/2+b*r^3
private def P1 (b r : ℝ) := r+3*b*r^2
private def P2 (b r : ℝ) := 1+6*b*r

private theorem twice_ibp (b : ℝ) {φ : ℝ → ℝ} (ht : Test φ) :
    (∫ r, P b r * deriv (deriv φ) r)=∫ r, P2 b r*φ r := by
  have d1 (x : ℝ) : HasDerivAt (P b) (P1 b x) x := by
    unfold P P1
    convert (((hasDerivAt_id x).pow 2).div_const 2).add (((hasDerivAt_id x).pow 3).const_mul b) using 1
    · funext y; rfl
    · dsimp; ring
  have d2 (x : ℝ) : HasDerivAt (P1 b) (P2 b x) x := by
    unfold P1 P2
    convert (hasDerivAt_id x).add (((hasDerivAt_id x).pow 2).const_mul (3*b)) using 1
    · funext y; rfl
    · dsimp; ring
  have c (f g : ℝ → ℝ) (hf : Continuous f) (hg : Continuous g) (cg : HasCompactSupport g) :
      Integrable (f*g) := (hf.mul hg).integrable_of_hasCompactSupport cg.mul_left
  have h1 := (contDiff_infty_iff_deriv.mp ht.1).2
  have cp : Continuous (P b) := by unfold P; fun_prop
  have c1 : Continuous (P1 b) := by unfold P1; fun_prop
  have c2 : Continuous (P2 b) := by unfold P2; fun_prop
  have first := integral_mul_deriv_eq_deriv_mul_of_integrable
    (fun x _ => d1 x) (fun x _ => (h1.differentiable (by simp) x).hasDerivAt)
    (c _ _ cp (h1.continuous_deriv (by simp)) ht.2.1.deriv.deriv)
    (c _ _ c1 h1.continuous ht.2.1.deriv) (c _ _ cp h1.continuous ht.2.1.deriv)
  have second := integral_mul_deriv_eq_deriv_mul_of_integrable
    (fun x _ => d2 x) (fun x _ => (ht.1.differentiable (by simp) x).hasDerivAt)
    (c _ _ c1 h1.continuous ht.2.1.deriv) (c _ _ c2 ht.1.continuous ht.2.1)
    (c _ _ c1 ht.1.continuous ht.2.1)
  rw [first,second,neg_neg]

private theorem Vpos (q : RayL2) {r : ℝ} (hr : 0<r) :
    0≤radialHartreePotential (fun y => ‖rayField q y‖^4) r := by
  unfold radialHartreePotential
  apply mul_nonneg (by unfold hartreeKappa; positivity)
  apply integral_nonneg_of_ae
  filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioi (a:=(0:ℝ)))] with y hy
  exact mul_nonneg (mul_nonneg (le_of_lt hy) (hartreeRadialLog_nonneg r y hr hy)) (by positivity)

/-- The real component of every nonnegative moment inside the matching
radius has a strictly negative instantaneous derivative, uniformly in
the real part of the datum. -/
theorem inward_rhs {q : RayL2} {δ b : ℝ} (hδ : δ≤1/4) (hb : -(1/8:ℝ)≤b)
    (shape : ∀ r∈Ioo 0 δ, (energyPrimitive q r).im=P b r)
    {φ : ℝ → ℝ} (ht : Test φ) (hs : tsupport φ ⊆ Ioo 0 δ) (hn : ∀ r, 0≤φ r) :
    (testedRHS φ q).re≤ -(1/2:ℝ)*(∫ r, φ r) := by
  let row := fun r : ℝ => energyPrimitive q r*((deriv (deriv φ) r:ℝ):ℂ) +
    ((r:ℂ)*complexRadialHartreeNonlinearity (rayField q) r)*(φ r:ℂ)
  have hi : Integrable row := integrable_rhs_row ht q
  have imInt : Integrable (fun r => (row r).im) := Complex.imCLM.integrable_comp hi
  have cP : Continuous (P b) := by unfold P; fun_prop
  have cP2 : Continuous (P2 b) := by unfold P2; fun_prop
  have h1 := (contDiff_infty_iff_deriv.mp ht.1).2
  have lower : (∫ r, P b r*deriv (deriv φ) r) ≤ ∫ r, (row r).im := by
    apply integral_mono ((cP.mul (h1.continuous_deriv (by simp))).integrable_of_hasCompactSupport ht.2.1.deriv.deriv.mul_left) imInt
    intro r
    by_cases h : r∈tsupport φ
    · have hr := hs h
      have p0 : 0≤P b r := by
        have l := mul_le_mul_of_nonneg_right hb hr.1.le
        unfold P
        have fac : 0≤1/2+b*r := by linarith [hr.2]
        nlinarith [mul_nonneg (sq_nonneg r) fac]
      have rim : 0≤(rayField q r).im := by
        rw [rayField,Complex.div_ofReal_im,shape r hr]
        exact div_nonneg p0 hr.1.le
      simp only [row,Complex.add_im,Complex.im_mul_ofReal,shape r hr,complexRadialHartreeNonlinearity,
        Complex.im_ofReal_mul]
      apply le_add_of_nonneg_right
      rw [← Complex.ofReal_mul,Complex.im_ofReal_mul]
      positivity [Vpos q hr.1,hn r,hr.1]
    · have hφ := image_eq_zero_of_notMem_tsupport h
      have hd := deriv_of_notMem_tsupport (fun h' => h (tsupport_deriv_subset h'))
      simp [row,hφ,hd]
  have lower2 : (1/2:ℝ)*(∫ r, φ r) ≤ ∫ r, P2 b r*φ r := by
    rw [←integral_const_mul]
    apply integral_mono ((ht.1.continuous.integrable_of_hasCompactSupport ht.2.1).const_mul _)
      ((cP2.mul ht.1.continuous).integrable_of_hasCompactSupport ht.2.1.mul_left)
    intro r
    by_cases h : r∈tsupport φ
    · have hr := hs h
      apply mul_le_mul_of_nonneg_right _ (hn r)
      unfold P2
      linarith [mul_le_mul_of_nonneg_right hb hr.1.le,hr.2]
    · simp [image_eq_zero_of_notMem_tsupport h]
  have im : (∫ r, row r).im = ∫ r, (row r).im := (integral_im hi).symm
  change (Complex.I*(∫ r, row r)).re≤_
  rw [Complex.I_mul_re,im,twice_ibp b ht] at *
  linarith

theorem matched_inward_rhs {δ b l : ℝ} (hd : 0<δ) (hδ : δ≤1/4) (hb : -(1/8:ℝ)≤b)
    (hl : 0<l) (matchAt : ∀ r, |r|≤δ → QuadraticTerminalRadiation.radiation δ b r=r/2+b*r^2)
    {φ : ℝ → ℝ} (ht : Test φ) (hs : tsupport φ ⊆ Ioo 0 δ) (hn : ∀ r, 0≤φ r) :
    (testedRHS φ (ground hl+Complex.I • radiationCoordinate hd b)).re ≤
      -(1/2:ℝ)*(∫ r, φ r) := by
  apply inward_rhs hδ hb _ ht hs hn
  intro r hr
  rw [primitive_add,primitive_complex_smul,radiation_primitive hd b hr.1,ground_primitive hl hr.1,
    matchAt r ((abs_of_pos hr.1).symm ▸ hr.2.le)]
  simp only [Complex.add_im,Complex.ofReal_im,Complex.I_mul_im,Complex.ofReal_re,zero_add]
  unfold P
  ring

/-- Uniform sequential stability of a fixed physical test for two moving
energy-bounded profiles. Neither profile is required to converge strongly. -/
theorem rhs_difference_vanishes {φ : ℝ → ℝ} (ht : Test φ) {A B : ℕ → RayL2} {M : ℝ}
    (bounded : ∀ n, ‖B n‖≤M) (error : Tendsto (fun n => ‖A n-B n‖) atTop (𝓝 0)) :
    Tendsto (fun n => testedRHS φ (A n)-testedRHS φ (B n)) atTop (𝓝 0) := by
  have err := tendsto_zero_iff_norm_tendsto_zero.mpr error
  apply tendsto_of_subseq_tendsto
  intro a ha
  obtain ⟨k,hk,v,hv⟩ := QuadraticWeakCompactness.countable_energy_subsequence
    (q:=fun n _ => B (a n)) (M:=fun _ => M) (fun n _ => bounded (a n))
  have hB := (hv 0).2
  have hA (w : RayL2) : Tendsto (fun n => ⟪w,A (a (k n))⟫_ℂ) atTop (𝓝 ⟪w,v 0⟫_ℂ) := by
    have diff := ((innerSL ℂ w).continuous.tendsto 0).comp (err.comp (ha.comp hk.tendsto_atTop))
    simpa only [Function.comp_def,innerSL_apply_apply,inner_sub_right,inner_zero_right,zero_add,
      sub_add_cancel] using diff.add (hB w)
  have H := QuadraticWeakEnergyClosure.testedRHS_of_weak_energy hA φ ht.1 ht.2.1 ht.2.2
  have G := QuadraticWeakEnergyClosure.testedRHS_of_weak_energy hB φ ht.1 ht.2.1 ht.2.2
  exact ⟨k,by simpa only [sub_self] using H.sub G⟩

#print axioms rhs_difference_vanishes
#print axioms matched_inward_rhs
end HBL.TypeIIDynamicSelection.GalerkinMatchedVelocity
