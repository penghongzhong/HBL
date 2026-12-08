import HBL.TypeIIDynamicSelection.QuadraticCentralPotential
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.FDeriv.Measurable

/-! Subtracting the true central moment yields an integrable unit
kernel. The differentiated difference consequently has a uniform
spatial bound, without division by the observation radius. -/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace HBL.TypeIIDynamicSelection.QuadraticCenteredGradient
open HBL.Modulation.Monopole HBL.Modulation.AffineTail
open HBL.TypeIIDynamicSelection.RadialWeakNonlinearity
open HBL.TypeIIDynamicSelection.QuadraticCentralPotential (centralMoment c kernel_large_radius)

def defect (z : ℝ) := z*hartreeRadialLog 1 z-2
def gradConstant := |c| *∫ z in Ioi (0:ℝ), |defect z|
private abbrev μ : Measure ℝ := volume.restrict (Ioi 0)

private theorem kernel_int : Integrable defect μ := by
  have md : Measurable defect := by unfold defect hartreeRadialLog; fun_prop
  have j := unit_row_integrable.mono_set (show Ioc (0:ℝ) 2 ⊆ Ioi 0 from fun _ h => h.1)
  have i2 : IntegrableOn (fun _ : ℝ => (2:ℝ)) (Ioc 0 2) := integrableOn_const (by simp)
  have near : IntegrableOn defect (Ioc 0 2) := by
    apply ((j.const_mul 4).add i2).mono' md.aestronglyMeasurable
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioc (a := (0:ℝ)) (b := 2))] with z hz
    have hz0 : 0<z := hz.1
    have hl := hartreeRadialLog_nonneg _ _ zero_lt_one hz0
    have nn : 0 ≤ row 1 z := div_nonneg hl hz0.le
    have e : z*hartreeRadialLog 1 z=z^2*row 1 z := by unfold row; field_simp
    have a := abs_sub (z*hartreeRadialLog 1 z) 2
    rw [abs_of_nonneg (mul_nonneg hz0.le hl),e,abs_of_pos (by norm_num : (0:ℝ)<2)] at a
    change |z*hartreeRadialLog 1 z-2| ≤ 4*row 1 z+2
    rw [e]
    nlinarith only [a,mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hz0.le hz.2 2) nn]
  have far : IntegrableOn defect (Ioi (2:ℝ)) := by
    have i := integrableOn_Ioi_rpow_of_lt (show (-2:ℝ)< -1 by norm_num) (show (0:ℝ)<2 by norm_num)
    apply (i.const_mul 4).mono' md.aestronglyMeasurable
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (2:ℝ)))] with z hz
    have h := kernel_large_radius hz
    change |z*hartreeRadialLog 1 z-2| ≤ 4*z^(-2:ℝ)
    rw [Real.rpow_neg (by linarith [show (2:ℝ)<z from hz] : 0 ≤ z)]
    exact_mod_cast h
  change IntegrableOn defect (Ioi 0)
  rw [← Ioc_union_Ioi_eq_Ioi (show (0:ℝ) ≤ 2 by norm_num)]
  exact near.union far

private theorem unit_repr (f : ℝ → ℝ) {r : ℝ} (hr : 0 < r) :
    radialHartreePotential f r = c*r*∫ z in Ioi (0:ℝ), (z*hartreeRadialLog 1 z)*f (r*z) := by
  have h := integral_comp_mul_left_Ioi' (fun y => y*hartreeRadialLog r y*f y) 0 hr
  have he (z : ℝ) : r*z*hartreeRadialLog r (r*z)*f (r*z) =
      r*(z*hartreeRadialLog 1 z*f (r*z)) := by
    unfold hartreeRadialLog
    rw [show r+r*z=r*(1+z) by ring,show r-r*z=r*(1-z) by ring,abs_mul,abs_of_pos hr,
      mul_div_mul_left _ _ hr.ne']
    ring
  simp only [he,integral_const_mul,smul_eq_mul,mul_zero] at h
  rw [radialHartreePotential,← h]
  unfold c
  field_simp

private theorem product_int {f : ℝ → ℝ} {B x : ℝ} (hx : 0 < x) (mf : Measurable f)
    (b : ∀ y, 0 < y → |f y| ≤ B) : Integrable (fun z => defect z*f (x*z)) μ := by
  apply (kernel_int.abs.const_mul B).mono' (show Measurable (fun z => defect z*f (x*z)) by unfold defect hartreeRadialLog; fun_prop).aestronglyMeasurable
  filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (0:ℝ)))] with z hz
  rw [Real.norm_eq_abs,abs_mul,mul_comm B]
  exact mul_le_mul_of_nonneg_left (b _ (mul_pos hx hz)) (abs_nonneg _)

private theorem center_repr {f : ℝ → ℝ} {B r : ℝ} (hr : 0 < r) (mf : Measurable f)
    (i : Integrable f μ) (b : ∀ y, 0 < y → |f y| ≤ B) :
    radialHartreePotential f r = centralMoment f+c*r*∫ z in Ioi (0:ℝ), defect z*f (r*z) := by
  change IntegrableOn f (Ioi 0) at i
  have s : IntegrableOn (fun z => f (r*z)) (Ioi 0) :=
    (integrableOn_Ioi_comp_mul_left_iff f 0 hr).2 (by simpa only [mul_zero] using i)
  have I := product_int hr mf b
  have e (z : ℝ) : z*hartreeRadialLog 1 z*f (r*z) = defect z*f (r*z)+2*f (r*z) := by unfold defect; ring
  have h := integral_comp_mul_left_Ioi' f 0 hr
  simp only [smul_eq_mul,mul_zero] at h
  rw [unit_repr f hr]
  simp only [e,integral_add I (s.const_mul 2),integral_const_mul,centralMoment,← h]
  ring

/-- The difference from the physical center and its true radial derivative
obey the same Lipschitz constant for any bounded radial first jet. -/
theorem true_gradient_with_identity {f : ℝ → ℝ} {B r : ℝ} (hr : 0 < r)
    (mf : Measurable f) (i : IntegrableOn f (Ioi 0))
    (df : ∀ y, 0 < y → DifferentiableAt ℝ f y)
    (b : ∀ y, 0 < y → |f y|+|y*deriv f y| ≤ B) :
    DifferentiableAt ℝ (radialHartreePotential f) r ∧
    |radialHartreePotential f r-centralMoment f| ≤ gradConstant*B*r ∧
    |deriv (radialHartreePotential f) r| ≤ gradConstant*B ∧
    deriv (radialHartreePotential f) r = c * ∫ z in Ioi (0:ℝ),
      defect z*(f (r*z)+(r*z)*deriv f (r*z)) := by
  let g := fun y => f y+y*deriv f y
  have mg : Measurable g := mf.add (measurable_id.mul (measurable_deriv f))
  have bf (y : ℝ) (hy : 0 < y) : |f y| ≤ B := (le_add_of_nonneg_right (abs_nonneg _)).trans (b y hy)
  have bg (y : ℝ) (hy : 0 < y) : |g y| ≤ B := (abs_add_le _ _).trans (b y hy)
  have bd {u : ℝ → ℝ} (m : Measurable u) (hu : ∀ y, 0 < y → |u y| ≤ B) :
      |∫ z in Ioi (0:ℝ), defect z*u (r*z)| ≤ B*∫ z in Ioi (0:ℝ), |defect z| := by
    have ii := product_int hr m hu
    rw [← Real.norm_eq_abs,← integral_const_mul]
    apply (norm_integral_le_integral_norm _).trans
    apply integral_mono_ae ii.norm (kernel_int.abs.const_mul B)
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (0:ℝ)))] with z hz
    rw [Real.norm_eq_abs,abs_mul,mul_comm B]
    exact mul_le_mul_of_nonneg_left (hu _ (mul_pos hr hz)) (abs_nonneg _)
  let F := fun x z => x*(defect z*f (x*z))
  let G := fun x z => defect z*g (x*z)
  have H : HasDerivAt (fun x => ∫ z, F x z ∂μ) (∫ z, G r z ∂μ) r := by
    apply (hasDerivAt_integral_of_dominated_loc_of_deriv_le (s:=Ioi 0) (F:=F) (F':=G)
      (bound:=fun z => B*|defect z|) (Ioi_mem_nhds hr) ?_ ?_ ?_ ?_ ?_ ?_).2
    · apply Eventually.of_forall
      intro x
      apply Measurable.aestronglyMeasurable
      unfold F defect hartreeRadialLog
      fun_prop
    · exact (product_int hr mf bf).const_mul r
    · apply Measurable.aestronglyMeasurable
      unfold G defect hartreeRadialLog
      fun_prop
    · filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (0:ℝ)))] with z hz
      intro x hx
      change |defect z*g (x*z)| ≤ _
      rw [abs_mul,mul_comm B]
      exact mul_le_mul_of_nonneg_left (bg _ (mul_pos hx hz)) (abs_nonneg _)
    · exact kernel_int.abs.const_mul B
    · filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (0:ℝ)))] with z hz
      intro x hx
      have d := ((df _ (mul_pos hx hz)).hasDerivAt.comp x ((hasDerivAt_id x).mul_const z)).const_mul (defect z)
      apply ((hasDerivAt_id x).mul d).congr_deriv
      dsimp [G,g]; ring
  have HH := (H.const_mul c).const_add (centralMoment f)
  have e : radialHartreePotential f =ᶠ[𝓝 r] fun x => centralMoment f+c*(∫ z, F x z ∂μ) := by
    filter_upwards [Ioi_mem_nhds hr] with x hx
    rw [center_repr hx mf i bf]
    simp only [F,integral_const_mul,mul_assoc]
  have d := HH.congr_of_eventuallyEq e
  refine ⟨d.differentiableAt,?_,?_,?_⟩
  · rw [center_repr hr mf i bf,add_sub_cancel_left,abs_mul,abs_mul,abs_of_pos hr]
    have hh := mul_le_mul_of_nonneg_left (bd mf bf) (mul_nonneg (abs_nonneg c) hr.le)
    unfold gradConstant; nlinarith only [hh]
  · rw [d.deriv,abs_mul]
    have hh := mul_le_mul_of_nonneg_left (bd mg bg) (abs_nonneg c)
    unfold gradConstant G
    nlinarith only [hh]

  · exact d.deriv

/-- The difference from the physical center and its true radial derivative
obey the same Lipschitz constant for any bounded radial first jet. -/
theorem true_centered_gradient {f : ℝ → ℝ} {B r : ℝ} (hr : 0 < r)
    (mf : Measurable f) (i : IntegrableOn f (Ioi 0))
    (df : ∀ y, 0 < y → DifferentiableAt ℝ f y)
    (b : ∀ y, 0 < y → |f y|+|y*deriv f y| ≤ B) :
    DifferentiableAt ℝ (radialHartreePotential f) r ∧
    |radialHartreePotential f r-centralMoment f| ≤ gradConstant*B*r ∧
    |deriv (radialHartreePotential f) r| ≤ gradConstant*B := by
  obtain ⟨d,p,q,_⟩ := true_gradient_with_identity hr mf i df b
  exact ⟨d,p,q⟩

theorem row_of_bounded_integrable {f : ℝ → ℝ} {B r : ℝ} (hr : 0<r) (mf : Measurable f)
    (i : IntegrableOn f (Ioi 0)) (b : ∀ y, 0<y → |f y| ≤ B) :
    IntegrableOn (fun y => y*hartreeRadialLog r y*f y) (Ioi 0) := by
  let F := fun y => y*hartreeRadialLog r y*f y
  have s : IntegrableOn (fun z => f (r*z)) (Ioi 0) :=
    (integrableOn_Ioi_comp_mul_left_iff f 0 hr).2 (by simpa only [mul_zero] using i)
  have h := ((product_int hr mf b).add (s.const_mul 2)).const_mul r
  have e (z : ℝ) : F (r*z) = r*(defect z*f (r*z)+2*f (r*z)) := by
    unfold F defect hartreeRadialLog
    rw [show r+r*z=r*(1+z) by ring,show r-r*z=r*(1-z) by ring,abs_mul,abs_of_pos hr,mul_div_mul_left _ _ hr.ne']
    ring
  have iF : IntegrableOn (fun z => F (r*z)) (Ioi 0) := by simpa only [e,Pi.add_apply,IntegrableOn,μ] using h
  simpa only [mul_zero] using (integrableOn_Ioi_comp_mul_left_iff F 0 hr).1 iF

def eulerDensity (f : ℝ → ℝ) (y : ℝ) := f y+y*deriv f y

/-- A density vanishing at the axis gives a true gradient of order r near the
axis as soon as its Euler derivative obeys the indicated physical moments. -/
theorem true_weighted_gradient {f : ℝ → ℝ} {B A r : ℝ} (hr : 0<r) (hA : 0≤A)
    (mf : Measurable f) (i : IntegrableOn f (Ioi 0))
    (df : ∀ y, 0<y → DifferentiableAt ℝ f y)
    (b : ∀ y, 0<y → |f y|+|y*deriv f y| ≤ B)
    (ig : IntegrableOn (eulerDensity f) (Ioi 0)) (ag : ∀ y, 0<y → |eulerDensity f y| ≤ A*y)
    (iw : IntegrableOn (fun y => |eulerDensity f y|/y^2) (Ioi 0)) :
    |deriv (radialHartreePotential f) r| ≤
      (c*(A*(∫ z in Ioi (0:ℝ), QuadraticCentralPotential.nearWeight z)+4*∫ y in Ioi (0:ℝ), |eulerDensity f y|/y^2))*r := by
  let g := fun y => f y+y*deriv f y
  have mg : Measurable g := mf.add (measurable_id.mul (measurable_deriv f))
  have bg (y : ℝ) (hy : 0<y) : |g y| ≤ B := (abs_add_le _ _).trans (b y hy)
  obtain ⟨_,_,_,d⟩ := true_gradient_with_identity hr mf i df b
  have e : radialHartreePotential g r-centralMoment g=r*deriv (radialHartreePotential f) r := by
    rw [center_repr hr mg ig bg,d]; dsimp [g]; ring
  have w := QuadraticCentralPotential.physical_center_second_order g mg hA hr ig ag iw
  rw [e,abs_mul,abs_of_pos hr] at w
  change _ ≤ (c*(A*(∫ z in Ioi (0:ℝ), QuadraticCentralPotential.nearWeight z)+4*∫ y in Ioi (0:ℝ), |g y|/y^2))*r
  by_contra! no
  have bad := mul_lt_mul_of_pos_left no hr
  nlinarith only [w,bad]

#print axioms true_weighted_gradient
#print axioms true_centered_gradient
end HBL.TypeIIDynamicSelection.QuadraticCenteredGradient
