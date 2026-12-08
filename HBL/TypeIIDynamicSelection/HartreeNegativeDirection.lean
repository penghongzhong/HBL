import HBL.TypeIIDynamicSelection.QuadraticStaticHessian
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! A genuine radial negative direction with finite mass and variance.
The test is (1+r²)⁻², which avoids the mass divergence of the bubble. -/
noncomputable section
open MeasureTheory Set Filter
open scoped Topology
namespace HBL.TypeIIDynamicSelection.HartreeNegativeDirection
open HBL.Modulation HBL.Modulation.Monopole HBL.Modulation.AffineTail
open HBL.TypeIIDynamicSelection.QuadraticStaticHessian
open HBL.TypeIIDynamicSelection.RadialHartreePotentialEnergy
private abbrev μ := rayMeasure
def trial (r : ℝ) := 1/(1+r^2)^2
private def M (r : ℝ) := r^2/(1+r^2)^6
private def K (r : ℝ) := r^4/(1+r^2)^6

private theorem trial_d (r : ℝ) : HasDerivAt trial (-4*r/(1+r^2)^3) r := by
  apply ((hasDerivAt_const r (1:ℝ)).div ((((hasDerivAt_id r).pow 2).const_add 1).pow 2) (by dsimp; positivity)).congr_deriv
  dsimp
  field_simp
  ring

private theorem mass_d (r : ℝ) : massDensity trial r=M r := by
  unfold massDensity trial M
  rw [show bubble r^4=(bubble r^2)^2 by ring,bubble_sq]
  field_simp

private theorem kin_d (r : ℝ) : r^2*(deriv trial r)^2=16*K r := by
  rw [(trial_d r).deriv]
  unfold K
  field_simp
  ring

private theorem major {f : ℝ → ℝ} (mf : Measurable f) (pos : ∀ r, 0 ≤ f r)
    (h : ∀ r, f r ≤ (1+r^2)⁻¹) : Integrable f μ :=
  integrable_inv_one_add_sq.integrableOn.mono' mf.aestronglyMeasurable
    (Eventually.of_forall fun r => (Real.norm_of_nonneg (pos _)).symm ▸ h r)

private theorem int_M : Integrable M μ := by
  apply major (by unfold M; fun_prop) (fun r => by unfold M; positivity)
  intro r
  unfold M
  field_simp
  nlinarith only [sq_nonneg r,sq_nonneg (r^2),sq_nonneg (r^3),sq_nonneg (r^4),sq_nonneg (r^5),sq_nonneg (r^6)]

private theorem int_K : Integrable K μ := by
  apply major (by unfold K; fun_prop) (fun r => by unfold K; positivity)
  intro r
  unfold K
  field_simp
  nlinarith only [sq_nonneg r,sq_nonneg (r^2),sq_nonneg (r^3),sq_nonneg (r^4),sq_nonneg (r^5),sq_nonneg (r^6)]

theorem trial_has_variance :
    Integrable (fun r => r^2*trial r^2) μ ∧ Integrable (fun r => r^4*trial r^2) μ := by
  constructor <;> apply major (by unfold trial; fun_prop) (fun r => by positivity) <;> intro r <;>
    unfold trial <;> field_simp <;> nlinarith only [sq_nonneg r,sq_nonneg (r^2),sq_nonneg (r^3),sq_nonneg (r^4)]

private def F (r : ℝ) := r^3/(1+r^2)^5
private theorem F_jet (r : ℝ) : HasDerivAt F (3*M r-7*K r) r := by
  apply (((hasDerivAt_id r).pow 3).div ((((hasDerivAt_id r).pow 2).const_add 1).pow 5) (by dsimp; positivity)).congr_deriv
  dsimp [M,K]
  field_simp
  ring

private theorem F_limit : Tendsto F atTop (𝓝 0) := by
  apply squeeze_zero' _ _ (tendsto_inv_atTop_zero (𝕜:=ℝ))
  · filter_upwards [Ioi_mem_atTop (0:ℝ)] with r hr
    change 0 < r at hr
    dsimp [F]
    positivity
  · filter_upwards [Ioi_mem_atTop (0:ℝ)] with r hr
    dsimp [F]
    rw [←one_div]
    apply (div_le_div_iff₀ (by positivity) hr).2
    nlinarith only [sq_nonneg r,sq_nonneg (r^2),sq_nonneg (r^3),sq_nonneg (r^4),sq_nonneg (r^5)]

theorem trial_kinetic_mass : 7*kinetic trial = 48*mass trial := by
  have h : ∫ r in Ioi (0:ℝ), 3*M r-7*K r = 0 := by
    simpa [F] using (integral_Ioi_of_hasDerivAt_of_tendsto' (a:=0) (fun r _ => F_jet r)
      ((int_M.const_mul 3).sub (int_K.const_mul 7)) F_limit)
  rw [integral_sub (int_M.const_mul 3) (int_K.const_mul 7),integral_const_mul,integral_const_mul] at h
  unfold kinetic mass
  simp_rw [mass_d,kin_d,integral_const_mul]
  linarith

/-- A concrete nonzero finite-variance negative test for the real block. -/
theorem trial_negative :
    Integrable (massDensity trial) μ ∧ 0 < mass trial ∧
      realForm trial ≤ -(15/7)*mass trial ∧ realForm trial < 0 := by
  have id : massDensity trial=M := funext mass_d
  have i : Integrable (massDensity trial) μ := id ▸ int_M
  have pos : 0 < mass trial := by
    unfold mass
    rw [id]
    apply (integral_pos_iff_support_of_nonneg (fun r => by dsimp [M]; positivity) int_M).2
    have h : Ioi (0:ℝ) ⊆ Function.support M := by
      intro r hr
      change 0 < r at hr
      exact Function.mem_support.mpr (show 0 < M r by unfold M; positivity).ne'
    exact lt_of_lt_of_le (by simp [μ,rayMeasure]) (measure_mono h)
  have non : 0 ≤ nonlocalForm trial := by
    unfold nonlocalForm
    apply integral_nonneg_of_ae
    have posR : ∀ᵐ r : ℝ ∂μ, 0 < r := ae_restrict_mem measurableSet_Ioi
    have src (r : ℝ) : 0 ≤ source trial r := by change 0 ≤ (Real.sqrt (1+r^2))⁻¹^3 * (1/(1+r^2)^2); positivity
    filter_upwards [posR] with r hr
    have in0 : 0 ≤ ∫y, y*hartreeRadialLog r y*source trial y ∂μ := by
      apply integral_nonneg_of_ae
      filter_upwards [posR] with y hy
      exact mul_nonneg (mul_nonneg hy.le (hartreeRadialLog_nonneg _ _ hr hy)) (src y)
    unfold radialHartreePotential hartreeKappa
    exact mul_nonneg (mul_nonneg (sq_nonneg r) (src r)) (mul_nonneg (by positivity) in0)
  have eq := trial_kinetic_mass
  have bd : realForm trial ≤ -(15/7)*mass trial := by unfold realForm; linarith
  exact ⟨i,pos,bd,by linarith⟩

#print axioms trial_has_variance
#print axioms trial_kinetic_mass
#print axioms trial_negative
end HBL.TypeIIDynamicSelection.HartreeNegativeDirection
