import HBL.TypeIIDynamicSelection.QuadraticStaticHessian
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Measure.OpenPos

/-! The actual imaginary Hessian has a ground-state square factorization
and no square-integrable radial null vector. -/
noncomputable section
open MeasureTheory Set Filter
open scoped Topology
namespace HBL.TypeIIDynamicSelection.HartreePhaseForm
open HBL.Modulation HBL.Modulation.Monopole
open HBL.TypeIIDynamicSelection.QuadraticStaticHessian
open HBL.TypeIIDynamicSelection.RadialHartreePotentialEnergy
private abbrev μ := rayMeasure

private def A (g : ℝ → ℝ) (r : ℝ) := r^2*g r^2
private def K (g : ℝ → ℝ) (r : ℝ) := r^2*(deriv g r)^2
def groundSquare (g : ℝ → ℝ) (r : ℝ) := r^2*(deriv g r+r/(1+r^2)*g r)^2
private def F (g : ℝ → ℝ) (r : ℝ) := r^3/(1+r^2)*g r^2

private theorem mval (g : ℝ → ℝ) (r : ℝ) : massDensity g r=A g r/(1+r^2)^2 := by
  unfold massDensity A
  rw [show bubble r^4=(bubble r^2)^2 by ring,bubble_sq]
  field_simp

private theorem F_d {g : ℝ → ℝ} (gc : ContDiff ℝ 1 g) (r : ℝ) :
    HasDerivAt (F g) (groundSquare g r-K g r+3*massDensity g r) r := by
  apply ((((hasDerivAt_id r).pow 3).div (((hasDerivAt_id r).pow 2).const_add 1) (by dsimp; positivity)).mul
    ((gc.differentiable one_ne_zero r).hasDerivAt.pow 2)).congr_deriv
  rw [mval]
  dsimp [groundSquare,K,A]
  field_simp
  ring

private theorem Sq_c {g : ℝ → ℝ} (gc : ContDiff ℝ 1 g) : Continuous (groundSquare g) := by
  have := gc.continuous
  have := gc.continuous_deriv le_rfl
  unfold groundSquare
  fun_prop (disch := first | assumption | (intros; positivity))

/-- The boundary term r³g²/(1+r²) tends to zero using finite mass and
kinetic energy. No compact support or boundary limit is imposed. -/
theorem phase_square_identity {g : ℝ → ℝ} (gc : ContDiff ℝ 1 g)
    (iA : Integrable (fun r => r^2*g r^2) μ) (iK : Integrable (fun r => r^2*(deriv g r)^2) μ) :
    Integrable (groundSquare g) μ ∧ imagForm g = ∫r, groundSquare g r ∂μ ∧ 0 ≤ imagForm g := by
  have mA : Measurable (A g) := (measurable_id.pow_const 2).mul (gc.continuous.measurable.pow_const 2)
  have mM : Measurable (massDensity g) := by
    simp_rw [funext (mval g)]
    exact mA.div ((measurable_const.add (measurable_id.pow_const 2)).pow_const 2)
  have iM : Integrable (massDensity g) μ := iA.mono' mM.aestronglyMeasurable (Eventually.of_forall fun r => by
    rw [mval,Real.norm_of_nonneg (by unfold A; positivity)]
    apply (div_le_iff₀ (by positivity)).2
    exact le_mul_of_one_le_right (by unfold A; positivity) (one_le_pow₀ (by nlinarith [sq_nonneg r])))
  have ratio (r : ℝ) : |r/(1+r^2)| ≤ 1 := by
    rw [abs_div,abs_of_pos (by positivity : 0<1+r^2),div_le_one (by positivity)]
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg (r-1),sq_nonneg (r+1)]
  have sqB (r : ℝ) : groundSquare g r ≤ 2*(K g r+A g r) := by
    have h := pow_le_pow_left₀ (abs_nonneg _) (ratio r) 2
    rw [sq_abs,one_pow] at h
    have aux := mul_le_mul_of_nonneg_right h (sq_nonneg (g r))
    dsimp [groundSquare,K,A]
    nlinarith only [mul_nonneg (sq_nonneg r) (sq_nonneg (deriv g r-r/(1+r^2)*g r)),
      mul_le_mul_of_nonneg_left aux (sq_nonneg r)]
  have iS : Integrable (groundSquare g) μ := ((iK.add iA).const_mul 2).mono' (Sq_c gc).measurable.aestronglyMeasurable
    (Eventually.of_forall fun r => (Real.norm_of_nonneg (by unfold groundSquare; positivity : 0 ≤ groundSquare g r)).symm ▸ sqB r)
  have pos : ∀ᵐ r : ℝ ∂μ, 0 < r := ae_restrict_mem measurableSet_Ioi
  have iF : Integrable (F g) μ := by
    apply iA.mono' (Measurable.aestronglyMeasurable (by unfold F; have := gc.continuous.measurable; fun_prop))
    filter_upwards [pos] with r hr
    rw [show F g r=(r/(1+r^2))*A g r by dsimp [F,A]; ring,Real.norm_eq_abs,abs_mul,
      abs_of_nonneg (by unfold A; positivity : 0≤A g r)]
    exact mul_le_of_le_one_left (by unfold A; positivity) (ratio r)
  let D := fun r => groundSquare g r-K g r+3*massDensity g r
  have iD : Integrable D μ := (iS.sub iK).add (iM.const_mul 3)
  have lim : Tendsto (F g) atTop (𝓝 0) := tendsto_zero_of_hasDerivAt_of_integrableOn_Ioi
    (fun r _ => F_d gc r) iD iF
  have ht : (∫r, D r ∂μ)=0 := by
    simpa [F] using (integral_Ioi_of_hasDerivAt_of_tendsto' (a:=0) (fun r _ => F_d gc r) iD lim)
  dsimp only [D] at ht
  have iSK : Integrable (fun r => groundSquare g r-K g r) μ := iS.sub iK
  rw [integral_add iSK (iM.const_mul 3),integral_sub iS (show Integrable (K g) μ from iK),integral_const_mul] at ht
  have eq : imagForm g = ∫r, groundSquare g r ∂μ := by change (∫r, K g r ∂μ)-3*(∫r, massDensity g r ∂μ)=_; linarith
  exact ⟨iS,eq,eq ▸ integral_nonneg (fun r => by unfold groundSquare; positivity)⟩

private theorem sjet (r : ℝ) : HasDerivAt (fun x : ℝ => Real.sqrt (1+x^2)) (r/Real.sqrt (1+r^2)) r := by
  apply ((Real.hasDerivAt_sqrt (by positivity : 1+r^2≠0)).comp r (((hasDerivAt_id r).pow 2).const_add 1)).congr_deriv
  dsimp
  ring

/-- Equality forces the phase mode; finite physical mass eliminates that
mode, so a radial L² perturbation of zero phase energy vanishes. -/
theorem phase_kernel_trivial {g : ℝ → ℝ} (gc : ContDiff ℝ 1 g)
    (iA : Integrable (fun r => r^2*g r^2) μ) (iK : Integrable (fun r => r^2*(deriv g r)^2) μ)
    (hz : imagForm g=0) : ∀ r > 0, g r=0 := by
  obtain ⟨iS,eq,_⟩ := phase_square_identity gc iA iK
  have ae : groundSquare g =ᵐ[μ] 0 := (integral_eq_zero_iff_of_nonneg (fun r => by unfold groundSquare; positivity) iS).mp (eq.symm.trans hz)
  have ez := MeasureTheory.Measure.eqOn_open_of_ae_eq ae isOpen_Ioi (Sq_c gc).continuousOn continuousOn_const
  let V := fun r : ℝ => Real.sqrt (1+r^2)*g r
  have j (r : ℝ) := (sjet r).mul ((gc.differentiable one_ne_zero r).hasDerivAt)
  have vd : DifferentiableOn ℝ V (Ioi 0) := fun r _ => (j r).differentiableAt.differentiableWithinAt
  have dz : (Ioi (0:ℝ)).EqOn (deriv V) 0 := by
    intro r hr
    have hr0 : 0 < r := hr
    have ss := ez hr
    change r^2*(deriv g r+r/(1+r^2)*g r)^2=0 at ss
    have le : deriv g r+r/(1+r^2)*g r=0 := by
      exact (sq_eq_zero_iff).mp ((mul_eq_zero.mp ss).resolve_left (pow_ne_zero _ hr0.ne'))
    rw [show deriv V r = _ from (j r).deriv]
    simp only [Pi.zero_apply]
    field_simp at le ⊢
    rw [Real.sq_sqrt (by positivity)]
    linarith
  obtain ⟨c,vc⟩ := isOpen_Ioi.exists_is_const_of_deriv_eq_zero isPreconnected_Ioi vd dz
  have cr (r : ℝ) (hr : 0 < r) : g r=c/Real.sqrt (1+r^2) := by
    apply (eq_div_iff (by positivity)).2
    simpa only [V,mul_comm] using vc r hr
  have cz : c=0 := by
    by_contra hn
    have hA : IntegrableOn (fun r : ℝ => r^2*g r^2) (Ioi 1) := (show IntegrableOn (fun r : ℝ => r^2*g r^2) (Ioi 0) volume from iA).mono_set (Ioi_subset_Ioi (by norm_num : (0:ℝ) ≤ 1))
    have hC : IntegrableOn (fun _ : ℝ => c^2/2) (Ioi 1) := by
      apply hA.mono' aestronglyMeasurable_const
      filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioi (a:=(1:ℝ)))] with r hr
      change 1 < r at hr
      rw [Real.norm_of_nonneg (by positivity : 0≤c^2/2),cr r (by linarith),div_pow,Real.sq_sqrt (by positivity)]
      field_simp
      nlinarith only [mul_nonneg (sq_nonneg c) (show 0≤r^2-1 by nlinarith [sq_nonneg (r-1)])]
    simp [integrableOn_const_iff,hn] at hC
  intro r hr
  simp [cr r hr,cz]

#print axioms phase_square_identity
#print axioms phase_kernel_trivial
end HBL.TypeIIDynamicSelection.HartreePhaseForm
