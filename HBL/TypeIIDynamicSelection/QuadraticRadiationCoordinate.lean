import HBL.TypeIIDynamicSelection.QuadraticTerminalRadiation
import HBL.TypeIIDynamicSelection.QuadraticCriticalDilation

/-! The energy-coordinate cost of the matched physical terminal radiation. -/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology InnerProductSpace ENNReal
namespace HBL.TypeIIDynamicSelection.QuadraticRadiationCoordinate
open HBL.TypeIIDynamicSelection.TerminalMassRigidity HBL.TypeIIDynamicSelection.QuadraticCriticalDilation
open HBL.TypeIIDynamicSelection.QuadraticTerminalRadiation

private def shape (n : ℕ) (y : ℝ) : ℂ :=
  (((1-Real.smoothTransition (y-1))*Real.smoothTransition (y+1)*y^n : ℝ):ℂ)
private theorem shape_smooth (n : ℕ) : ContDiff ℝ 1 (shape n) := by
  unfold shape
  apply Complex.ofRealCLM.contDiff.comp
  apply ContDiff.mul _ (contDiff_id.pow _)
  apply ContDiff.mul
  · exact contDiff_const.sub (Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const))
  · exact Real.smoothTransition.contDiff.comp (contDiff_id.add contDiff_const)
private theorem shape_compact (n : ℕ) : HasCompactSupport (shape n) := by
  apply HasCompactSupport.of_support_subset_isCompact (K:=Icc (-1:ℝ) 2) isCompact_Icc
  intro x hx
  by_contra! h
  rcases lt_or_ge x (-1) with hn|hp
  · apply hx; simp [shape,Real.smoothTransition.zero_of_nonpos (by linarith : x+1≤0)]
  · have hi : 1≤x-1 := by by_contra! h'; exact h ⟨hp,by linarith⟩
    apply hx; simp [shape,Real.smoothTransition.one_of_one_le hi]

private def fixedJet (n : ℕ) := (Ioi (0:ℝ)).indicator (deriv (shape n))
private theorem fixed_mem (n : ℕ) : MemLp (fixedJet n) 2 volume :=
  MemLp.indicator measurableSet_Ioi.nullMeasurableSet (((shape_smooth n).continuous_deriv (by norm_num)).memLp_of_hasCompactSupport
    (shape_compact n).deriv)
private def fixed (n : ℕ) : RayL2 := (fixed_mem n).toLp _
private theorem fixed_positive (n : ℕ) : ∀ᵐ r : ℝ, r≤0 → fixed n r=0 := by
  filter_upwards [(fixed_mem n).coeFn_toLp] with r hr hn
  change (fixed n : ℝ → ℂ) r = fixedJet n r at hr
  rw [hr,fixedJet,indicator_of_notMem (s:=Ioi (0:ℝ)) (not_lt.mpr hn)]
private theorem fixed_primitive (n : ℕ) (hn : n≠0) {r : ℝ} (hr : 0<r) :
    energyPrimitive (fixed n) r = shape n r := by
  have aeJet : ∀ᵐ x ∂(volume.restrict (Ioc (0:ℝ) r)), fixed n x = deriv (shape n) x := by
    filter_upwards [ae_restrict_of_ae (fixed_mem n).coeFn_toLp,
      ae_restrict_mem (μ:=volume) (measurableSet_Ioc (a:=(0:ℝ)) (b:=r))] with x hx hm
    rw [fixed,hx,fixedJet,indicator_of_mem (s:=Ioi (0:ℝ)) hm.1]
  rw [energyPrimitive,integral_congr_ae aeJet,←intervalIntegral.integral_of_le hr.le,
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x _ => ((shape_smooth n).differentiable (by norm_num) x).hasDerivAt)
      (((shape_smooth n).continuous_deriv (by norm_num)).intervalIntegrable _ _)]
  simp [shape,zero_pow hn]

theorem primitive_real_smul (c : ℝ) (v : RayL2) (r : ℝ) :
    energyPrimitive (c • v) r = c • energyPrimitive v r := by
  unfold energyPrimitive
  rw [← integral_smul]
  exact integral_congr_ae (ae_restrict_of_ae (Lp.coeFn_smul c v))
theorem primitive_complex_smul (c : ℂ) (v : RayL2) (r : ℝ) :
    energyPrimitive (c • v) r = c * energyPrimitive v r := by
  unfold energyPrimitive
  rw [← integral_const_mul]
  exact integral_congr_ae (ae_restrict_of_ae (Lp.coeFn_smul c v))

/-- The coordinate whose primitive is r times the actual terminal radiation. -/
def radiationCoordinate {δ : ℝ} (hd : 0<δ) (d : ℝ) : RayL2 :=
  (δ*Real.sqrt δ/2) • dilate δ⁻¹ (inv_pos.mpr hd) (fixed 2) +
    (d*δ^2*Real.sqrt δ) • dilate δ⁻¹ (inv_pos.mpr hd) (fixed 3)

theorem radiation_positive {δ : ℝ} (hd : 0<δ) (d : ℝ) :
    ∀ᵐ r : ℝ, r≤0 → radiationCoordinate hd d r=0 := by
  unfold radiationCoordinate
  filter_upwards [Lp.coeFn_add ((δ*Real.sqrt δ/2) • dilate δ⁻¹ (inv_pos.mpr hd) (fixed 2))
    ((d*δ^2*Real.sqrt δ) • dilate δ⁻¹ (inv_pos.mpr hd) (fixed 3)),
    Lp.coeFn_smul (δ*Real.sqrt δ/2) (dilate δ⁻¹ (inv_pos.mpr hd) (fixed 2)),
    Lp.coeFn_smul (d*δ^2*Real.sqrt δ) (dilate δ⁻¹ (inv_pos.mpr hd) (fixed 3)),
    dilate_positive (inv_pos.mpr hd) (fixed_positive 2),
    dilate_positive (inv_pos.mpr hd) (fixed_positive 3)] with r ha hb hc h2 h3 hn
  simp only [ha,Pi.add_apply,hb,hc,Pi.smul_apply,h2 hn,h3 hn,smul_zero,add_zero]

theorem radiation_primitive {δ r : ℝ} (hd : 0<δ) (d : ℝ) (hr : 0<r) :
    energyPrimitive (radiationCoordinate hd d) r = ((r*radiation δ d r:ℝ):ℂ) := by
  let y := δ⁻¹*r
  have hy : 0<y := mul_pos (inv_pos.mpr hd) hr
  have hij : y=r/δ := by dsimp [y]; ring
  rw [radiationCoordinate,primitive_add,primitive_real_smul,primitive_real_smul,
    primitive_dilate _ hr.le,primitive_dilate _ hr.le,fixed_primitive _ (by decide) hy,
    fixed_primitive _ (by decide) hy]
  change _ • ((Real.sqrt δ⁻¹)⁻¹ • shape 2 y) + _ • ((Real.sqrt δ⁻¹)⁻¹ • shape 3 y) = _
  have atY (n : ℕ) : shape n y = ((cutoff δ r*y^n:ℝ):ℂ) := by
    unfold shape cutoff
    rw [Real.smoothTransition.one_of_one_le (by linarith : 1≤y+1),mul_one,abs_of_pos hr,hij]
  rw [atY 2,atY 3,Real.sqrt_inv,inv_inv]
  simp only [Complex.real_smul,←Complex.ofReal_mul,←Complex.ofReal_add,radiation,Complex.ofReal_inj]
  dsimp only [y]
  have hs := Real.sq_sqrt hd.le
  field_simp
  linear_combination (cutoff δ r*(1+2*d*r))*hs

def radiationConstant : ℝ := ‖fixed 2‖+‖fixed 3‖

/-- Uniform O(δ^(3/2)) physical energy norm, including the cutoff derivative. -/
theorem radiation_bound {δ d : ℝ} (hd : 0<δ) (hs : δ≤1) (hD : |d|≤1) :
    ‖radiationCoordinate hd d‖ ≤ radiationConstant * (δ*Real.sqrt δ) := by
  unfold radiationCoordinate
  apply (norm_add_le _ _).trans
  simp only [norm_smul,Real.norm_eq_abs,abs_mul,abs_div,abs_of_pos hd,abs_of_nonneg (Real.sqrt_nonneg _),
    abs_of_nonneg (sq_nonneg δ),abs_of_pos (by norm_num : 0<(2:ℝ)),dilate_isometry,radiationConstant]
  have hd2 : δ^2≤δ := by nlinarith [mul_nonneg hd.le (sub_nonneg.mpr hs)]
  have hd3 : |d| * δ^2 ≤ δ := (mul_le_of_le_one_left (sq_nonneg _) hD).trans hd2
  nlinarith only [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hd3 (Real.sqrt_nonneg δ)) (norm_nonneg (fixed 3)),
    show 0 ≤ δ*Real.sqrt δ*‖fixed 2‖ by positivity]

#print axioms radiation_primitive
#print axioms radiation_bound
end HBL.TypeIIDynamicSelection.QuadraticRadiationCoordinate
