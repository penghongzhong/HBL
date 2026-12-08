import HBL.RadialHartreeBubbleExact
import HBL.AffineTailHartreeIntegrability
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Tactic

/-! Estimates of the true radial Riesz potential on the two physical length
scales. Rescaling the integration variable fixes the logarithmic singularity
before differentiating the actual potential. -/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace HBL.TypeIIDynamicSelection.QuadraticPotentialJet
open HBL.Modulation HBL.Modulation.AffineTail HBL.Modulation.Monopole

def densityProfile (a y : ℝ) : ℝ := a^2 / (a^2+y^2)^2
def envelope (a y : ℝ) : ℝ := densityProfile a y + a * densityProfile 1 y
def potentialEnvelope (a r : ℝ) : ℝ := 3 * (a/(a^2+r^2)+a/(1+r^2))
private def K (z : ℝ) : ℝ := z * hartreeRadialLog 1 z
private def c : ℝ := 2*Real.pi*hartreeKappa

private theorem cpos : 0 < c := by unfold c hartreeKappa; positivity

private theorem Kmeas : Measurable K := by unfold K hartreeRadialLog; fun_prop

private theorem Knn {z : ℝ} (hz : 0 < z) : 0 ≤ K z :=
  mul_nonneg hz.le (hartreeRadialLog_nonneg _ _ zero_lt_one hz)

private theorem log_dilate {x : ℝ} (hx : 0 < x) (z : ℝ) :
    hartreeRadialLog x (x*z) = hartreeRadialLog 1 z := by
  unfold hartreeRadialLog
  rw [show x+x*z=x*(1+z) by ring, show x-x*z=x*(1-z) by ring, abs_mul,
    abs_of_pos hx, mul_div_mul_left _ _ hx.ne']

private theorem rescaled_potential (f : ℝ → ℝ) {x : ℝ} (hx : 0 < x) :
    radialHartreePotential f x = c*x * ∫ z in Ioi (0:ℝ), K z * f (x*z) := by
  have h := integral_comp_mul_left_Ioi' (fun y => y * hartreeRadialLog x y * f y) 0 hx
  have he (y : ℝ) : x*y * hartreeRadialLog x (x*y) * f (x*y) = x * (K y * f (x*y)) := by
    rw [log_dilate hx]; unfold K; ring
  simp only [he,integral_const_mul,smul_eq_mul,mul_zero] at h
  unfold radialHartreePotential
  rw [← h]
  unfold c
  field_simp

private theorem profile_dilate {a : ℝ} (ha : 0 < a) (x z : ℝ) :
    densityProfile a (x*z) = (a^2)⁻¹ * (bubble ((x/a)*z))^4 := by
  unfold densityProfile
  rw [show bubble ((x/a)*z)^4 = (bubble ((x/a)*z)^2)^2 by ring, bubble_sq]
  field_simp

private theorem unit_integrable {x : ℝ} (hx : 0 < x) :
    IntegrableOn (fun z => K z * bubble (x*z)^4) (Ioi 0) := by
  have h := (integrableOn_Ioi_comp_mul_left_iff (fun y => y*hartreeRadialLog x y*bubble y^4) 0 hx).mpr
    (by simpa only [mul_zero] using radialHartreeBubble_four_integrable hx)
  have e (y : ℝ) : x⁻¹*(x*y*hartreeRadialLog x (x*y)*bubble (x*y)^4) = K y * bubble (x*y)^4 := by
    rw [log_dilate hx]; unfold K; field_simp
  exact (h.const_mul x⁻¹).congr (Eventually.of_forall e)

private theorem profile_row {a x : ℝ} (ha : 0 < a) (hx : 0 < x) :
    IntegrableOn (fun z => K z * densityProfile a (x*z)) (Ioi 0) ∧
      (c*x)*(∫ z in Ioi (0:ℝ), K z * densityProfile a (x*z)) = 3*a/(a^2+x^2) := by
  have hq := div_pos hx ha
  have e (z : ℝ) : K z * densityProfile a (x*z) = (a^2)⁻¹ * (K z * (bubble ((x/a)*z))^4) := by
    rw [profile_dilate ha]; ring
  constructor
  · exact ((unit_integrable hq).const_mul _).congr (Eventually.of_forall fun z => (e z).symm)
  · have hb := radialHartreePotential_bubble_four hq
    rw [rescaled_potential _ hq,bubble_sq] at hb
    simp only [e,integral_const_mul]
    calc
      _ = a⁻¹*(c*(x/a) * ∫ z in Ioi (0:ℝ), K z * bubble (x/a*z)^4) := by ring
      _ = _ := by
        rw [hb]
        field_simp

private theorem envelope_row {a x : ℝ} (ha : 0 < a) (hx : 0 < x) :
    IntegrableOn (fun z => K z * envelope a (x*z)) (Ioi 0) ∧
      (c*x)*(∫ z in Ioi (0:ℝ), K z * envelope a (x*z)) = potentialEnvelope a x := by
  obtain ⟨h₁,e₁⟩ := profile_row ha hx
  obtain ⟨h₂,e₂⟩ := profile_row zero_lt_one hx
  have e (z : ℝ) : K z * envelope a (x*z) = K z * densityProfile a (x*z) +
      a*(K z * densityProfile 1 (x*z)) := by unfold envelope; ring
  constructor
  · exact (h₁.add (h₂.const_mul a)).congr (Eventually.of_forall fun z => (e z).symm)
  · simp only [e,integral_add h₁ (h₂.const_mul a),integral_const_mul,mul_add]
    rw [mul_left_comm (c*x) a,e₁,e₂]
    unfold potentialEnvelope
    ring

private theorem envelope_antitone {a x y : ℝ} (ha : 0 < a) (hx : 0 ≤ x) (hy : x ≤ y) :
    envelope a y ≤ envelope a x := by
  have hp (k : ℝ) (hk : 0 < k) : densityProfile k y ≤ densityProfile k x := by
    unfold densityProfile
    exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
      (pow_le_pow_left₀ (by positivity) (add_le_add le_rfl (pow_le_pow_left₀ hx hy 2)) 2)
  exact add_le_add (hp _ ha) (mul_le_mul_of_nonneg_left (hp _ zero_lt_one) ha.le)

private theorem kernel_bound {a A x : ℝ} {f : ℝ → ℝ} (ha : 0 < a) (hx : 0 < x)
    (hm : Measurable f) (hf : ∀ y, 0 < y → |f y| ≤ A*envelope a y) :
    IntegrableOn (fun z => K z * f (x*z)) (Ioi 0) ∧
      |radialHartreePotential f x| ≤ A*potentialEnvelope a x := by
  obtain ⟨hi,he⟩ := envelope_row ha hx
  have hb : ∀ᵐ z ∂volume.restrict (Ioi 0), ‖K z * f (x*z)‖ ≤ A*(K z*envelope a (x*z)) := by
    filter_upwards [ae_restrict_mem (measurableSet_Ioi (a:=(0:ℝ)))] with z hz
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (Knn hz),mul_left_comm]
    exact mul_le_mul_of_nonneg_left (hf _ (mul_pos hx hz)) (Knn hz)
  have hI := (hi.const_mul A).mono'
    (Kmeas.mul (hm.comp (measurable_const.mul measurable_id))).aestronglyMeasurable hb
  refine ⟨hI,?_⟩
  rw [rescaled_potential _ hx,abs_mul,abs_of_pos (mul_pos cpos hx)]
  have hnorm := (norm_integral_le_integral_norm (fun z => K z * f (x*z)) (μ:=volume.restrict (Ioi 0))).trans
    (integral_mono_ae hI.norm (hi.const_mul A) hb)
  rw [Real.norm_eq_abs,integral_const_mul] at hnorm
  simpa only [← he,mul_left_comm A (c*x)] using mul_le_mul_of_nonneg_left hnorm (mul_pos cpos hx).le

/-- The radial derivative is computed after scaling out the location of the
logarithmic singularity. Both bounds keep the exact two-scale potential. -/
theorem true_potential_jet {a A : ℝ} {f : ℝ → ℝ} (ha : 0 < a) (hm : Measurable f)
    (hd : ∀ y, 0 < y → DifferentiableAt ℝ f y)
    (hj : ∀ y, 0 < y → |f y| + |y*deriv f y| ≤ A * envelope a y)
    {r : ℝ} (hr : 0 < r) :
    HasDerivAt (radialHartreePotential f)
      (radialHartreePotential (fun y => f y+y*deriv f y) r / r) r ∧
    |radialHartreePotential f r| ≤ A * potentialEnvelope a r ∧
    |r*deriv (radialHartreePotential f) r| ≤ A * potentialEnvelope a r := by
  let g (y : ℝ) := f y + y*deriv f y
  have hg : Measurable g := hm.add (measurable_id.mul (measurable_deriv f))
  have boundf (y : ℝ) (hy : 0 < y) : |f y| ≤ A*envelope a y := by
    linarith [hj y hy,abs_nonneg (y*deriv f y)]
  have boundg (y : ℝ) (hy : 0 < y) : |g y| ≤ A*envelope a y := (abs_add_le _ _).trans (hj y hy)
  have hA : 0 ≤ A := by
    have he : 0 < envelope a 1 := by unfold envelope densityProfile; positivity
    exact nonneg_of_mul_nonneg_left ((abs_nonneg _).trans (boundf 1 zero_lt_one)) he
  have hF := kernel_bound ha hr hm boundf
  have hG := kernel_bound ha hr hg boundg
  let F (x z : ℝ) := x * (K z * f (x*z))
  let G (x z : ℝ) := K z * g (x*z)
  have hhalf : 0 < r/2 := by linarith
  have hderiv : HasDerivAt (fun x => ∫ z in Ioi (0:ℝ), F x z)
      (∫ z in Ioi (0:ℝ), G r z) r := by
    apply (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (s:=Ioi (r/2)) (F:=F) (F':=G) (bound := fun z => A*(K z * envelope a ((r/2)*z)))
      (Ioi_mem_nhds (by linarith : r/2 < r)) ?_ ?_ ?_ ?_ ?_ ?_).2
    · apply Eventually.of_forall
      intro x
      exact (measurable_const.mul (Kmeas.mul (hm.comp (measurable_const.mul measurable_id)))).aestronglyMeasurable
    · exact hF.1.const_mul r
    · exact (Kmeas.mul (hg.comp (measurable_const.mul measurable_id))).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem (measurableSet_Ioi (a:=(0:ℝ)))] with z hz
      intro x hx
      have hx' : 0 < x := hhalf.trans hx
      have he := envelope_antitone ha (mul_pos hhalf hz).le (mul_le_mul_of_nonneg_right hx.le hz.le)
      change ‖K z * g (x*z)‖ ≤ _
      rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (Knn hz),mul_left_comm A]
      exact mul_le_mul_of_nonneg_left ((boundg _ (mul_pos hx' hz)).trans (mul_le_mul_of_nonneg_left he hA)) (Knn hz)
    · exact (envelope_row ha hhalf).1.const_mul A
    · filter_upwards [ae_restrict_mem (measurableSet_Ioi (a:=(0:ℝ)))] with z hz
      intro x hx
      have hz' := ((hd _ (mul_pos (hhalf.trans hx) hz)).hasDerivAt.comp x ((hasDerivAt_id x).mul_const z)).const_mul (K z)
      apply ((hasDerivAt_id x).mul hz').congr_deriv
      dsimp [G,g]
      ring
  have e : radialHartreePotential f =ᶠ[𝓝 r] fun x => c * ∫ z in Ioi (0:ℝ), F x z := by
    filter_upwards [Ioi_mem_nhds hr] with x hx
    rw [rescaled_potential _ hx]
    simp only [F,integral_const_mul,mul_assoc]
  have d := (hderiv.const_mul c).congr_of_eventuallyEq e
  have hfinal : HasDerivAt (radialHartreePotential f) (radialHartreePotential g r/r) r := by
    apply d.congr_deriv
    rw [rescaled_potential _ hr]
    dsimp only [G]
    field_simp
  refine ⟨hfinal,hF.2,?_⟩
  rw [hfinal.deriv, mul_comm r, div_mul_cancel₀ _ hr.ne']
  exact hG.2


/-- The difference here is formed after evaluating both true Hartree potentials.
The conclusion includes both spatial derivatives, not only a pointwise row bound. -/
theorem physical_potential_difference {a A H : ℝ} {f h : ℝ → ℝ} (ha : 0 < a)
    (mf : Measurable f) (mh : Measurable h)
    (df : ∀ y, 0 < y → DifferentiableAt ℝ f y)
    (dh : ∀ y, 0 < y → DifferentiableAt ℝ h y)
    (J : ∀ y, 0 < y → |f y-h y| + |y*deriv (f-h) y| ≤ A * envelope a y)
    (B : ∀ y, 0 < y → |h y| + |y*deriv h y| ≤ H*densityProfile 1 y)
    {r : ℝ} (hr : 0 < r) :
    DifferentiableAt ℝ (radialHartreePotential f) r ∧ DifferentiableAt ℝ (radialHartreePotential h) r ∧
    |radialHartreePotential f r-radialHartreePotential h r| ≤ A*potentialEnvelope a r ∧
    |r*(deriv (radialHartreePotential f) r-deriv (radialHartreePotential h) r)| ≤ A*potentialEnvelope a r ∧
    |radialHartreePotential h r| ≤ 3*H/(1+r^2) ∧
    |r*deriv (radialHartreePotential h) r| ≤ 3*H/(1+r^2) := by
  have J' (y : ℝ) (hy : 0 < y) : |(f-h) y| + |y*deriv (f-h) y| ≤ A*envelope a y := J y hy
  have B' (y : ℝ) (hy : 0 < y) : |h y| + |y*deriv h y| ≤ (H/2)*envelope 1 y := by
    rw [show (H/2)*envelope 1 y = H*densityProfile 1 y by unfold envelope; ring]
    exact B y hy
  have d := true_potential_jet ha (mf.sub mh) (fun y hy => (df y hy).sub (dh y hy)) J' hr
  have b := true_potential_jet zero_lt_one mh dh B' hr
  have bh : (H/2)*potentialEnvelope 1 r = 3*H/(1+r^2) := by unfold potentialEnvelope; ring
  have subeq (x : ℝ) (hx : 0 < x) :
      radialHartreePotential f x = radialHartreePotential (f-h) x + radialHartreePotential h x := by
    have hI := (kernel_bound ha hx (mf.sub mh) (fun y hy =>
      le_trans (le_add_of_nonneg_right (abs_nonneg _)) (J' y hy))).1
    have hH := (kernel_bound zero_lt_one hx mh (fun y hy =>
      le_trans (le_add_of_nonneg_right (abs_nonneg _)) (B' y hy))).1
    simp only [rescaled_potential _ hx, ← mul_add, ← integral_add hI hH]
    congr 1
    apply integral_congr_ae
    exact Eventually.of_forall fun z => by simp only [Pi.sub_apply]; ring
  have germ : radialHartreePotential f =ᶠ[𝓝 r] fun x =>
      radialHartreePotential (f-h) x + radialHartreePotential h x := by
    filter_upwards [Ioi_mem_nhds hr] with x hx using subeq x hx
  have dg := (d.1.add b.1).congr_of_eventuallyEq germ
  refine ⟨dg.differentiableAt,b.1.differentiableAt,?_,?_,bh ▸ b.2.1,bh ▸ b.2.2⟩
  · simpa only [subeq r hr,add_sub_cancel_right] using d.2.1
  · simpa only [dg.deriv,b.1.deriv,add_sub_cancel_right,d.1.deriv] using d.2.2

#print axioms true_potential_jet
#print axioms physical_potential_difference
end HBL.TypeIIDynamicSelection.QuadraticPotentialJet
