import HBL.TypeIIDynamicSelection.HartreeBackgroundRemainder

/-! Critical radial Schur estimate for the actual moving-background power.
The majorant is measured in the radial Hardy and radial supremum norms. -/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace HBL.TypeIIDynamicSelection.HartreeBackgroundSchur
open HBL.Modulation.Monopole HBL.Modulation.AffineTail
open HBL.TypeIIDynamicSelection.RadialWeakNonlinearity
open HBL.TypeIIDynamicSelection.RadialHartreePotentialEnergy
open HBL.TypeIIDynamicSelection.MovingHartreeWork
open HBL.TypeIIDynamicSelection.HartreeBackgroundRemainder

private abbrev μ := rayMeasure
def schurConstant := |2*Real.pi*hartreeKappa| * rowMass

/-- The critical bilinear estimate on the true positive-ray kernel follows
from its constant logarithmic row mass. -/
theorem schur_envelope {E : ℝ → ℝ} (mE : Measurable E)
    (iE : Integrable (fun r => r^3*E r^8) μ) :
    Integrable (envelope E) (μ.prod μ) ∧
      (∫z, envelope E z ∂μ.prod μ) ≤ schurConstant * ∫r, r^3*E r^8 ∂μ := by
  let c := |2*Real.pi*hartreeKappa|
  let A := fun x : ℝ => c/2 * (x^3*E x^8)
  let G := fun z : ℝ × ℝ => A z.1 * row z.1 z.2
  have mG : Measurable G := by unfold G A c row hartreeRadialLog; fun_prop
  have mEn : Measurable (envelope E) := by unfold envelope kernel hartreeRadialLog; fun_prop
  have iA : Integrable A μ := iE.const_mul _
  have pos : ∀ᵐ r : ℝ ∂μ, 0 < r := ae_restrict_mem measurableSet_Ioi
  have hAp (x : ℝ) (hx : 0 < x) : 0 ≤ A x := by unfold A c; positivity
  have hGp (x y : ℝ) (hx : 0 < x) (hy : 0 < y) : 0 ≤ G (x,y) :=
    mul_nonneg (hAp _ hx) (div_nonneg (hartreeRadialLog_nonneg _ _ hx hy) hy.le)
  have grow (x : ℝ) (hx : 0 < x) :
      (∫y, G (x,y) ∂μ) = A x*rowMass := by
    change (∫y, A x*row x y ∂μ) = _
    rw [integral_const_mul,(row_integrable_mass hx).2,rowMass]
  have iG : Integrable G (μ.prod μ) := by
    apply (integrable_prod_iff mG.aestronglyMeasurable).2
    constructor
    · filter_upwards [pos] with x hx
      exact (row_integrable_mass hx).1.const_mul (A x)
    · apply (iA.mul_const rowMass).congr
      filter_upwards [pos] with x hx
      change A x * rowMass = ∫y, ‖G (x,y)‖ ∂μ
      rw [← grow _ hx]
      apply integral_congr_ae
      filter_upwards [pos] with y hy
      exact (Real.norm_of_nonneg (hGp _ _ hx hy)).symm
  have iS : Integrable (fun z => G z.swap) (μ.prod μ) := iG.swap
  have iT : Integrable (fun z => G z + G z.swap) (μ.prod μ) := iG.add iS
  have bound : ∀ᵐ z : ℝ × ℝ ∂μ.prod μ, ‖envelope E z‖ ≤ G z + G z.swap := by
    filter_upwards [(Measure.quasiMeasurePreserving_fst (μ:=μ) (ν:=μ)).ae pos,
      (Measure.quasiMeasurePreserving_snd (μ:=μ) (ν:=μ)).ae pos] with z h1 h2
    obtain ⟨x,y⟩ := z
    change 0 < x at h1
    change 0 < y at h2
    have hL := hartreeRadialLog_nonneg _ _ h1 h2
    have hs : hartreeRadialLog y x = hartreeRadialLog x y := by
      unfold hartreeRadialLog
      rw [add_comm y x,abs_sub_comm y x]
    have hcoef : 0 ≤ c * hartreeRadialLog x y / (2*x*y) := by dsimp [c]; positivity
    have hj : 0 ≤ (c * hartreeRadialLog x y / (2*x*y)) * (x^2*E x^4-y^2*E y^4)^2 :=
      mul_nonneg hcoef (sq_nonneg _)
    unfold envelope kernel G A row
    simp only [Prod.fst_swap,Prod.snd_swap]
    rw [Real.norm_of_nonneg (by positivity),abs_mul,abs_mul,abs_mul,abs_of_pos h1,abs_of_pos h2,abs_of_nonneg hL,hs]
    change c*x*y*hartreeRadialLog x y * E x^4 * E y^4 ≤ _
    suffices H : c/2*(x^3*E x^8)*(hartreeRadialLog x y/y) + c/2 * (y^3*E y^8)*(hartreeRadialLog x y/x) -
        c*x*y*hartreeRadialLog x y*E x^4*E y^4 =
        (c*hartreeRadialLog x y/(2*x*y))*(x^2*E x^4-y^2*E y^4)^2 by linarith
    field_simp
    ring
  have ien : Integrable (envelope E) (μ.prod μ) := iT.mono' mEn.aestronglyMeasurable bound
  refine ⟨ien,?_⟩
  have intG : (∫z, G z ∂μ.prod μ) = (c/2) * (∫r, r^3*E r^8 ∂μ)*rowMass := by
    rw [integral_prod _ iG,integral_congr_ae (pos.mono grow)]
    unfold A
    rw [integral_mul_const,integral_const_mul]
  calc
    _ ≤ ∫z, G z + G z.swap ∂μ.prod μ := by
      apply integral_mono_ae ien iT
      filter_upwards [bound] with z hz
      exact (le_abs_self _).trans hz
    _ = _ := by rw [integral_add iG iS,integral_prod_swap,intG]; unfold schurConstant c; ring

/-- Quantitative background work on the positive ray with explicit Hardy
mass and the critical radial supremum. -/
theorem background_work_hardy {v g d : ℝ → ℂ} {E : ℝ → ℝ} {e M : ℝ}
    (he : 0 ≤ e) (he' : e ≤ 1)
    (mv : Measurable v) (mg : Measurable g) (md : Measurable d) (mE : Measurable E)
    (hE : Integrable (fun r => E r^2) μ)
    (hM : ∀ r > 0, Real.sqrt r * E r ≤ M)
    (hv : ∀ r, ‖v r‖ ≤ E r) (hg : ∀ r, ‖g r‖ ≤ e * E r) (hd : ∀ r, ‖d r‖ ≤ E r)
    (c : ℝ) : |backgroundWork v (fun r => c • d r) g| ≤
      |c| * (120*e^2* (schurConstant * (M^6*(∫r, E r^2 ∂μ)))) := by
  have pos : ∀ᵐ r : ℝ ∂μ, 0 < r := ae_restrict_mem measurableSet_Ioi
  have bnd (r : ℝ) (hr : 0 < r) : r^3*E r^8 ≤ M^6*E r^2 := by
    have hp := pow_le_pow_left₀ (mul_nonneg (Real.sqrt_nonneg _) ((norm_nonneg _).trans (hv r))) (hM r hr) 6
    calc
      _ = (Real.sqrt r * E r)^6 * E r^2 := by
        rw [mul_pow,show (Real.sqrt r)^6 = ((Real.sqrt r)^2)^3 by ring,Real.sq_sqrt hr.le]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hp (sq_nonneg _)
  have i8 : Integrable (fun r => r^3*E r^8) μ := by
    apply (hE.const_mul (M^6)).mono' (by fun_prop)
    filter_upwards [pos] with r hr
    rw [Real.norm_of_nonneg (by positivity : 0 ≤ r^3*E r^8)]
    exact bnd _ hr
  have hs := schur_envelope mE i8
  have hi : (∫r, r^3*E r^8 ∂μ) ≤ M^6*(∫r, E r^2 ∂μ) := by
    rw [← integral_const_mul]
    exact integral_mono_ae i8 (hE.const_mul _) (pos.mono bnd)
  apply (background_work_speed_bound he he' mv mg md hs.1 hv hg hd c).trans
  have hn : 0 ≤ schurConstant := mul_nonneg (abs_nonneg _) rowMass_nonneg
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (hs.2.trans (mul_le_mul_of_nonneg_left hi hn)) (by positivity)) (abs_nonneg _)

#print axioms schur_envelope
#print axioms background_work_hardy
end HBL.TypeIIDynamicSelection.HartreeBackgroundSchur
