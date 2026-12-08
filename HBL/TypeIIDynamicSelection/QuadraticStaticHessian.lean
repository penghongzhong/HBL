import HBL.RadialHartreeBubbleExact
import HBL.AffineTailHartreeIntegrability
import HBL.TypeIIDynamicSelection.MovingHartreeWork

/-! Sharp Schur bound for the nonlocal block of the physical ground-state
Hessian. No regularity of the perturbation beyond weighted L² is needed. -/
noncomputable section
open MeasureTheory Set Filter
namespace HBL.TypeIIDynamicSelection.QuadraticStaticHessian
open HBL.Modulation HBL.Modulation.Monopole HBL.Modulation.AffineTail
open HBL.TypeIIDynamicSelection.RadialHartreePotentialEnergy
open HBL.TypeIIDynamicSelection.MovingHartreeWork
open scoped InnerProductSpace

private abbrev μ := rayMeasure
private abbrev W := HBL.Modulation.bubble
def kinetic (g : ℝ → ℝ) := ∫ r, r^2*(deriv g r)^2 ∂μ
def massDensity (g : ℝ → ℝ) (r : ℝ) := r^2*W r^4*g r^2
def mass (g : ℝ → ℝ) := ∫ r, massDensity g r ∂μ
def source (g : ℝ → ℝ) (r : ℝ) := W r^3*g r
def nonlocalForm (g : ℝ → ℝ) := ∫ r, r^2*source g r*radialHartreePotential (source g) r ∂μ
def realForm (g : ℝ → ℝ) := kinetic g - 9*mass g - 4*nonlocalForm g
def imagForm (g : ℝ → ℝ) := kinetic g - 3*mass g

private theorem prod_row (f h : ℝ → ℝ) {r : ℝ} (hr : 0 < r) :
    (∫ y, kernel (r,y)*f r*h y ∂μ) = r^2*f r*radialHartreePotential h r := by
  have eq (y : ℝ) : kernel (r,y)*f r*h y = (2*Real.pi*hartreeKappa*r*f r)*
      (y*hartreeRadialLog r y*h y) := by unfold kernel; ring
  simp_rw [eq,integral_const_mul]
  unfold radialHartreePotential
  field_simp

private theorem kernel_swap (z : ℝ × ℝ) : kernel z.swap = kernel z := by
  unfold kernel hartreeRadialLog
  simp only [Prod.fst_swap,Prod.snd_swap]
  rw [abs_sub_comm z.2 z.1,add_comm z.2 z.1]
  ring

private def majorRow (g : ℝ → ℝ) (z : ℝ × ℝ) :=
  kernel z*(W z.1*g z.1)^2*W z.2^4

private theorem major_row_integral (g : ℝ → ℝ) (mg : Measurable g) (ig : Integrable (massDensity g) μ) :
    Integrable (majorRow g) (μ.prod μ) ∧ (∫z, majorRow g z ∂μ.prod μ) = 3*mass g := by
  let A := fun r : ℝ => (W r*g r)^2
  let R := majorRow g
  have pos : ∀ᵐ r : ℝ ∂μ, 0 < r := ae_restrict_mem measurableSet_Ioi
  have mW : Measurable W := by unfold W bubble; fun_prop
  have mK : Measurable kernel := by unfold kernel hartreeRadialLog; fun_prop
  have mA : Measurable A := (mW.mul mg).pow_const 2
  have mR : Measurable R := (mK.mul (mA.comp measurable_fst)).mul ((mW.comp measurable_snd).pow_const 4)
  have kr (z : ℝ × ℝ) (hx : 0 < z.1) (hy : 0 < z.2) : 0 ≤ kernel z := by
    have hl := hartreeRadialLog_nonneg _ _ hx hy
    unfold kernel hartreeKappa
    positivity
  have rn (x y : ℝ) (hx : 0 < x) (hy : 0 < y) : 0 ≤ R (x,y) :=
    mul_nonneg (mul_nonneg (kr _ hx hy) (sq_nonneg _)) (by positivity)
  have rowval (r : ℝ) (hr : 0 < r) : (∫ y, R (r,y) ∂μ) = 3*massDensity g r := by
    change (∫ y, kernel (r,y)*A r*(W y)^4 ∂μ) = _
    rw [prod_row A (fun y => W y^4) hr,radialHartreePotential_bubble_four hr]
    unfold A massDensity
    ring
  have iR : Integrable R (μ.prod μ) := by
    apply (integrable_prod_iff mR.aestronglyMeasurable).2
    constructor
    · filter_upwards [pos] with r hr
      have hi := (radialHartreeBubble_four_integrable hr).const_mul (2*Real.pi*hartreeKappa*r*A r)
      apply hi.congr
      filter_upwards with y
      dsimp [R,majorRow,kernel]
      ring
    · apply (ig.const_mul 3).congr
      filter_upwards [pos] with r hr
      rw [← rowval r hr]
      exact integral_congr_ae (pos.mono fun y hy => (Real.norm_of_nonneg (rn _ _ hr hy)).symm)
  exact ⟨iR,by
    rw [integral_prod _ iR,integral_congr_ae (pos.mono rowval),integral_const_mul,mass]⟩

/-- Weighted Schur inequality with the exact ground-state normalization.
The first two conclusions give absolute integrability of the product and
of the actual radial-potential expression. -/
theorem sharp_nonlocal_schur (g : ℝ → ℝ) (mg : Measurable g) (ig : Integrable (massDensity g) μ) :
    Integrable (fun z : ℝ × ℝ => kernel z*source g z.1*source g z.2) (μ.prod μ) ∧
    Integrable (fun r => r^2*source g r*radialHartreePotential (source g) r) μ ∧
    |nonlocalForm g| ≤ 3*mass g := by
  let R := majorRow g
  let P := fun z : ℝ × ℝ => kernel z*source g z.1*source g z.2
  have pos : ∀ᵐ r : ℝ ∂μ, 0 < r := ae_restrict_mem measurableSet_Ioi
  have mW : Measurable W := by unfold W bubble; fun_prop
  have mK : Measurable kernel := by unfold kernel hartreeRadialLog; fun_prop
  have mS : Measurable (source g) := (mW.pow_const 3).mul mg
  have mP : Measurable P := (mK.mul (mS.comp measurable_fst)).mul (mS.comp measurable_snd)
  have kr (z : ℝ × ℝ) (hx : 0 < z.1) (hy : 0 < z.2) : 0 ≤ kernel z := by
    have hl := hartreeRadialLog_nonneg _ _ hx hy
    unfold kernel hartreeKappa
    positivity
  obtain ⟨iR,intR⟩ := major_row_integral g mg ig
  have iSw : Integrable (fun z : ℝ × ℝ => R z.swap) (μ.prod μ) := integrable_swap_iff.mpr iR
  have iMaj : Integrable (fun z : ℝ × ℝ => (1/2:ℝ)*(R z+R z.swap)) (μ.prod μ) :=
    (iR.add iSw).const_mul _
  have bd : ∀ᵐ z ∂μ.prod μ, ‖P z‖ ≤ (1/2:ℝ)*(R z+R z.swap) := by
    filter_upwards [(Measure.quasiMeasurePreserving_fst (μ:=μ) (ν:=μ)).ae pos,
      (Measure.quasiMeasurePreserving_snd (μ:=μ) (ν:=μ)).ae pos] with z hx hy
    have hk := kr z hx hy
    let a := (W z.1*g z.1)*W z.2^2
    let b := (W z.2*g z.2)*W z.1^2
    have hp : P z = kernel z*(a*b) := by unfold P a b source; ring
    have hr : R z+R z.swap = kernel z*(a^2+b^2) := by
      dsimp [R,majorRow,a,b]
      rw [kernel_swap]
      ring
    rw [hp,hr,Real.norm_eq_abs,abs_mul,abs_of_nonneg hk,abs_mul]
    have h : 2*(|a| * |b|) ≤ a^2+b^2 := by
      have hs := sq_nonneg (|a| - |b|)
      nlinarith only [hs,sq_abs a,sq_abs b]
    nlinarith only [mul_le_mul_of_nonneg_left h hk]
  have iP := iMaj.mono' mP.aestronglyMeasurable bd
  have intMaj : (∫ z, (1/2:ℝ)*(R z+R z.swap) ∂μ.prod μ) = 3*mass g := by
    rw [integral_const_mul,integral_add iR iSw,integral_prod_swap,intR]
    ring
  have ps : ∀ᵐ r ∂μ, (∫ y, P (r,y) ∂μ) = r^2*source g r*radialHartreePotential (source g) r :=
    pos.mono fun r hr => prod_row _ _ hr
  refine ⟨iP,(iP.integral_prod_left).congr ps,?_⟩
  have id : nonlocalForm g = ∫ z, P z ∂μ.prod μ := by
    rw [integral_prod _ iP,integral_congr_ae ps,nonlocalForm]
  rw [id,← Real.norm_eq_abs]
  exact (norm_integral_le_integral_norm _).trans ((integral_mono_ae iP.norm iMaj bd).trans_eq intMaj)

theorem hessian_lower_bounds (f g : ℝ → ℝ) (mf : Measurable f) (hf : Integrable (massDensity f) μ) :
    kinetic f - 21*mass f ≤ realForm f ∧ kinetic g-3*mass g = imagForm g := by
  have h := (le_abs_self (nonlocalForm f)).trans (sharp_nonlocal_schur f mf hf).2.2
  exact ⟨by unfold realForm; linarith,rfl⟩

/-- The actual differentiated Hartree interaction at W, as used in the
moving-reference energy identity, splits into the real and imaginary blocks.
All second-variation densities are absolutely integrable for weighted-L² data. -/
theorem physical_hessian_identity (f g : ℝ → ℝ) (mf : Measurable f) (mg : Measurable g)
    (if' : Integrable (massDensity f) μ) (ig : Integrable (massDensity g) μ) :
    let H := halfBackground (fun r => (W r : ℂ)) (fun r => (⟨f r,g r⟩ : ℂ))
      (fun r => (⟨f r,g r⟩ : ℂ))
    Integrable H (μ.prod μ) ∧
      kinetic f + kinetic g - (∫z, H z ∂μ.prod μ) = realForm f + imagForm g := by
  intro H
  let P := fun z : ℝ × ℝ => kernel z*source f z.1*source f z.2
  obtain ⟨iF,intF⟩ := major_row_integral f mf if'
  obtain ⟨iG,intG⟩ := major_row_integral g mg ig
  have iP : Integrable P (μ.prod μ) := (sharp_nonlocal_schur f mf if').1
  have ir (a x y : ℝ) : ⟪(a : ℂ),(⟨x,y⟩ : ℂ)⟫_ℝ = a*x := by
    rw [real_inner_eq_re_inner ℂ,RCLike.inner_apply']
    simp
  have inn (x y : ℝ) : ⟪(⟨x,y⟩ : ℂ),(⟨x,y⟩ : ℂ)⟫_ℝ = x^2+y^2 := by
    rw [real_inner_self_eq_norm_sq,Complex.sq_norm,Complex.normSq_apply]
    ring
  have wnorm (r : ℝ) : ‖(W r : ℂ)‖ = W r := by simp [W,bubble,Real.norm_eq_abs,abs_of_nonneg]
  have eq (z : ℝ × ℝ) : H z = (3*majorRow f z+majorRow g z) + 4*P z := by
    dsimp only [H,halfBackground]
    rw [ir,ir,inn,wnorm,wnorm]
    dsimp only [majorRow,P,source]
    ring
  rw [show H = (fun z => (3*majorRow f z+majorRow g z) + 4*P z) from funext eq]
  have iFG : Integrable (fun z => 3*majorRow f z + majorRow g z) (μ.prod μ) := (iF.const_mul 3).add iG
  refine ⟨iFG.add (iP.const_mul 4),?_⟩
  have intP : (∫z, P z ∂μ.prod μ) = nonlocalForm f := by
    rw [integral_prod _ iP]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioi (a:=(0:ℝ)))] with r hr
    exact prod_row _ _ hr
  rw [integral_add iFG (iP.const_mul 4),integral_add (iF.const_mul 3) iG,
    integral_const_mul,integral_const_mul,intF,intG,intP]
  unfold realForm imagForm
  ring

#print axioms physical_hessian_identity
#print axioms sharp_nonlocal_schur
#print axioms hessian_lower_bounds
end HBL.TypeIIDynamicSelection.QuadraticStaticHessian
