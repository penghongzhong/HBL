import HBL.TypeIIDynamicSelection.QuadraticSecondSource
import HBL.MonopoleFredholmTail
import HBL.TypeIIDynamicSelection.QuadraticPoissonEquation

/-! The fixed weighted second-order inverse is realized by a radial
Green representative. This verifies the original integral equation
including the uncut Hartree operator and its endpoint growth. -/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology RealInnerProductSpace
namespace HBL.TypeIIDynamicSelection.QuadraticSecondProfile

open HBL.L2Kernel HBL.Modulation HBL.Modulation.Monopole HBL.Modulation.AffineTail
open HBL.TypeIIDynamicSelection.QuadraticPoissonSeed
open HBL.TypeIIDynamicSelection.QuadraticSecondCharge
open HBL.TypeIIDynamicSelection.QuadraticSecondSource

private abbrev L := RealL2 halfLineMeasure
private abbrev a := weightedGreenDecay
def rhs (q : ℝ → ℝ) (r : ℝ) := 9*a r^2*q r+nonlocalApply q r

private theorem denominator (t : ℝ) : a t*(1+t^2)=1 := by
  unfold a weightedGreenDecay
  exact inv_mul_cancel₀ (by positivity)

private theorem real_source {y : L} {q : ℝ → ℝ}
    (hy : (y : ℝ → ℝ) =ᵐ[halfLineMeasure] fun t => a t*q t) :
    (fun t : ℝ => a t*(weightedPotentialOperator y) t) =ᵐ[halfLineMeasure] rhs q := by
  have hq := (memLp_congr_ae hy).mp (Lp.memLp y)
  have he : hq.toLp (fun t => a t*q t) = y := Lp.ext (hq.coeFn_toLp.trans hy.symm)
  have hn := weightedHartreeOperator_conjugation q hq
  rw [he] at hn
  have hop : weightedPotentialOperator y = (9:ℝ) • y + weightedHartreeOperator y := rfl
  rw [hop]
  filter_upwards [Lp.coeFn_add ((9:ℝ) • y) (weightedHartreeOperator y),
    Lp.coeFn_smul (9:ℝ) y,hn,hy] with t ht hs hi hqy
  rw [ht,Pi.add_apply,hs,Pi.smul_apply,smul_eq_mul,hi,hqy,mul_add,← mul_assoc (a t) (1+t^2),denominator t]
  unfold rhs
  ring

/-- Actual integral equation for a single second-correction profile.
The regular part has a uniform bound after multiplication by r;
the physical profile has at most logarithmic growth. -/
theorem exists_real_second_green_profile :
    ∃ (q : ℝ → ℝ) (k C : ℝ), 0 ≤ C ∧ q 0 = 0 ∧ Continuous q ∧
      MemLp (fun r => a r*q r) 2 halfLineMeasure ∧
      Integrable (rhs q) halfLineMeasure ∧
      (∀ r : ℝ, q r = seed source r+k*r+∫ t in Ioi (0:ℝ), min r t*rhs q t) ∧
      (∀ r : ℝ, 0 < r → |q r-seed source r-k*r| ≤ C) ∧
      (∀ r : ℝ, 0 < r → |q r/r| ≤ sourceBound*Real.log (1+r^2)/2+|k|+C/r) := by
  let z : L := weighted_seed_mem.toLp (fun r : ℝ => a r*seed source r)
  let k := 2*inner ℝ weightedScaleResonanceL2 (weightedPotentialOperator z)
  let u : L := z+k • affineVector
  obtain ⟨x,hx,_⟩ := concrete_second_fredholm.2.2
  let y : L := (x:L)+u
  let f := weightedPotentialOperator y
  have he : (x:L) = weightedFreeGreenOperator f := by
    change (x:L)-weightedFreeGreenOperator (weightedPotentialOperator (x:L)) =
      weightedFreeGreenOperator (weightedPotentialOperator u) at hx
    dsimp [f,y]
    rw [map_add,map_add]
    exact sub_eq_iff_eq_add'.mp hx
  let g := weightedGreenPrimitive f
  let q := fun r : ℝ => seed source r+k*r+g r
  have gx : ((x:L) : ℝ → ℝ) =ᵐ[halfLineMeasure] fun t => a t*g t := by
    rw [he]
    exact weightedFreeGreenOperator_ae_pointwise f
  have yy : (y : ℝ → ℝ) =ᵐ[halfLineMeasure] fun t => a t*q t := by
    filter_upwards [Lp.coeFn_add (x:L) u,Lp.coeFn_add z (k • affineVector),
      Lp.coeFn_smul k affineVector,affineVector_ae,weighted_seed_mem.coeFn_toLp,gx] with t H U K A Z G
    change ((x:L)+u) t = _
    rw [H,Pi.add_apply]
    change (x:L) t+(z+k • affineVector) t = _
    rw [U,Pi.add_apply,K,Pi.smul_apply,smul_eq_mul,A,G]
    change a t*g t+(weighted_seed_mem.toLp (fun r => a r*seed source r) t+k*(a t*t)) = _
    rw [Z]
    dsimp [q]
    ring
  have hsrc := real_source yy
  have ig : Integrable (rhs q) halfLineMeasure := (weightedGreen_source_integrable f).congr hsrc
  have eqg (r : ℝ) : g r = ∫ t in Ioi (0:ℝ), min r t*rhs q t := by
    unfold g weightedGreenPrimitive
    exact integral_congr_ae (hsrc.mono (fun t ht => congrArg (min r t*·) ht))
  have q0 : q 0 = 0 := by
    have g0 : g 0 = 0 := by rw [eqg]; exact halfLineMinGreen_zero _
    simp [q,g0,seed_interval source le_rfl]
  let C := weightedGreenPrimitiveBound f
  refine ⟨q,k,C,weightedGreenPrimitiveBound_nonneg _,q0,
    ((QuadraticPoissonEquation.seed_continuous sourceBound_nonneg source_measurable (fun _ hy => source_bound hy)).add
      (continuous_const.mul continuous_id)).add (weightedGreenPrimitive_continuous _),(memLp_congr_ae yy).mp (Lp.memLp y),ig,
    fun r => congrArg (seed source r+k*r+·) (eqg r),?_,?_⟩
  · intro r hr
    change |seed source r+k*r+g r-seed source r-k*r| ≤ _
    rw [show seed source r+k*r+g r-seed source r-k*r = g r by ring]
    exact weightedGreenPrimitive_abs_le_bound f hr
  · intro r hr
    have b := concrete_second_fredholm.1 r hr
    have gg := div_le_div_of_nonneg_right (weightedGreenPrimitive_abs_le_bound f hr) hr.le
    have b' : q r/r = seed source r/r+k+g r/r := by dsimp [q]; field_simp
    rw [b']
    have hh := abs_add_le (seed source r/r+k) (g r/r)
    have h' := abs_add_le (seed source r/r) k
    rw [abs_div,abs_of_pos hr] at hh
    change |seed source r/r+k+g r/r| ≤ _
    linarith only [hh,h',b,gg]

#print axioms exists_real_second_green_profile
end HBL.TypeIIDynamicSelection.QuadraticSecondProfile
