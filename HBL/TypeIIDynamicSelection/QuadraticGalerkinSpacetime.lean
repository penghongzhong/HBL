import HBL.TypeIIDynamicSelection.QuadraticGalerkinSequence
import HBL.TypeIIDynamicSelection.QuadraticStrichartzLimit

/-! The physical radial spacetime quantity is continuous on each Galerkin
space. An explicit frame integral and the conserved coefficient mass give
a finite bound on every bounded time interval. -/
noncomputable section
open Function Set Filter MeasureTheory
open scoped Topology ENNReal BigOperators
namespace HBL.TypeIIDynamicSelection.QuadraticGalerkinSpacetime
open TerminalMassRigidity QuadraticTypeII QuadraticWeakLimit QuadraticGalerkinFlow
open QuadraticGalerkinHartree QuadraticGalerkinSequence QuadraticGalerkinHierarchy QuadraticGalerkinODE
variable {ι : Type*} [Fintype ι] (E : Frame ι)

def annulus := ⋃ i : ι, tsupport (E.test i)
private theorem compact_annulus : IsCompact (annulus E) := isCompact_iUnion E.compact
private theorem positive_annulus : annulus E ⊆ Ioi (0:ℝ) := iUnion_subset E.positive

def modeGradient (i : ι) (r : ℝ) := (deriv (E.test i) r-shape E i r)/r

private theorem mode_zero (i : ι) {r : ℝ} (h : r∉tsupport (E.test i)) : modeGradient E i r=0 := by
  simp [modeGradient,shape,image_eq_zero_of_notMem_tsupport h,deriv_of_notMem_tsupport h]

private theorem mode_continuous (i : ι) : Continuous (modeGradient E i) := by
  apply continuous_iff_continuousAt.mpr
  intro r
  by_cases h : r∈tsupport (E.test i)
  · have p := (show 0<r from E.positive i h).ne'
    exact (((E.smooth i).continuous_deriv (by simp)).continuousAt.sub
      ((E.smooth i).continuous.continuousAt.div continuousAt_id p)).div continuousAt_id p
  · apply (continuousAt_const (y:=(0:ℝ))).congr_of_eventuallyEq
    filter_upwards [isClosed_tsupport (E.test i) |>.isOpen_compl |>.mem_nhds h] with x hx using mode_zero E i hx

def gradient (z : ι → ℂ) (r : ℝ) := ∑ i, z i*(modeGradient E i r:ℂ)
def density (z : ι → ℂ) (r : ℝ) := r^2*‖gradient E z r‖^6
def sixth (z : ι → ℂ) := ∫ r in annulus E, density E z r

def frameCost := ∫ r in annulus E, r^2*(∑ i, |modeGradient E i r|)^6

private theorem continuous_density : Continuous (density E).uncurry := by
  change Continuous (fun p : (ι→ℂ)×ℝ => p.2^2*‖∑ i, p.1 i*(modeGradient E i p.2:ℂ)‖^6)
  apply (continuous_snd.pow _).mul
  apply Continuous.pow _ 6
  apply Continuous.norm
  apply continuous_finsetSum
  intro i _
  exact ((continuous_apply i).comp continuous_fst).mul
    (Complex.continuous_ofReal.comp ((mode_continuous E i).comp continuous_snd))

theorem continuous_sixth : Continuous (sixth E) :=
  continuous_parametric_integral_of_continuous (continuous_density E) (compact_annulus E)

private theorem density_zero (z : ι→ℂ) {r : ℝ} (h : r∉annulus E) : density E z r=0 := by
  have each (i : ι) : r∉tsupport (E.test i) := fun hi => h (mem_iUnion_of_mem i hi)
  simp [density,gradient,fun i => mode_zero E i (each i)]

theorem sixth_formula (z : ι→ℂ) : radialGradientSixth (model E z) = ENNReal.ofReal (sixth E z) := by
  have dc : Continuous (density E z) := (continuous_density E).comp (continuous_const.prodMk continuous_id)
  have ds : HasCompactSupport (density E z) :=
    (compact_annulus E).of_isClosed_subset (isClosed_tsupport _) (closure_minimal
      (fun x hx => by by_contra h; exact hx (density_zero E z h)) (compact_annulus E).isClosed)
  have di := dc.integrable_of_hasCompactSupport (μ:=volume) ds
  have dpos (r : ℝ) : 0≤density E z r := by unfold density; positivity
  have whole : sixth E z=∫r, density E z r := setIntegral_eq_integral_of_forall_compl_eq_zero (fun _ => density_zero E z)
  have half : (∫r in Ioi (0:ℝ), density E z r)=∫r, density E z r :=
    setIntegral_eq_integral_of_forall_compl_eq_zero (fun r hr => density_zero E z (fun v => hr (positive_annulus E v)))
  rw [whole,←half,ofReal_integral_eq_lintegral_ofReal di.integrableOn (Eventually.of_forall dpos)]
  unfold radialGradientSixth
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_of_ae (s:=Ioi (0:ℝ)) (model_ae E z)] with r hr
  rw [hr,rayField_model]
  have grad : (jet E z r-field E z r)/(r:ℂ)=gradient E z r := by
    simp only [jet,field,gradient,modeGradient,Complex.ofReal_div,Complex.ofReal_sub,
      ←Finset.sum_sub_distrib,Finset.sum_div]
    exact Finset.sum_congr rfl (fun i _ => by rw [←mul_sub,mul_div_assoc])
  rw [grad,density,ENNReal.ofReal_mul (sq_nonneg _),ENNReal.ofReal_pow (norm_nonneg _),ofReal_norm]

theorem continuous_gradient_sixth : Continuous (fun z => radialGradientSixth (model E z)) := by
  simp only [sixth_formula]
  exact ENNReal.continuous_ofReal.comp (continuous_sixth E)

theorem frameCost_nonneg : 0≤frameCost E := integral_nonneg (fun r => by positivity)

theorem sixth_le_mass (z : ι → ℂ) : sixth E z ≤ mass z^3*frameCost E := by
  have mz : 0≤mass z := Finset.sum_nonneg (fun i _ => sq_nonneg ‖z i‖)
  have coord (i : ι) : ‖z i‖≤Real.sqrt (mass z) := by
    apply (Real.le_sqrt (norm_nonneg _) mz).2
    exact Finset.single_le_sum (fun j _ => sq_nonneg ‖z j‖) (Finset.mem_univ i)
  let B := fun r => ∑ i, |modeGradient E i r|
  have bc : Continuous B := continuous_finsetSum _ (fun i _ => (mode_continuous E i).abs)
  have cap (r : ℝ) : ‖gradient E z r‖≤Real.sqrt (mass z)*B r := by
    apply (norm_sum_le _ _).trans
    dsimp [B]
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (coord i) (abs_nonneg _)
  change (∫ r in annulus E, density E z r)≤mass z^3*(∫ r in annulus E, r^2*(B r)^6)
  rw [←integral_const_mul]
  apply integral_mono_ae
  · exact ((continuous_density E).comp (continuous_const.prodMk continuous_id)).continuousOn.integrableOn_compact (compact_annulus E)
  · exact (continuous_const.mul ((continuous_id.pow 2).mul (bc.pow 6))).continuousOn.integrableOn_compact (compact_annulus E)
  filter_upwards with r
  unfold density
  apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (cap r) 6) (sq_nonneg _)).trans_eq
  rw [mul_pow,show Real.sqrt (mass z)^6=(Real.sqrt (mass z)^2)^3 by ring,Real.sq_sqrt mz]
  ring

theorem orbit_gradient_bound (k : ℕ) (τ : ℝ) (z : Fin (count k) → ℂ) (t : ℝ) :
    radialGradientSixth (orbit k τ z t)≤ENNReal.ofReal (mass z^3*frameCost (frame k)) := by
  change radialGradientSixth (model (frame k) (coordinate k τ z t))≤_
  rw [sixth_formula]
  apply ENNReal.ofReal_le_ofReal
  simpa only [coordinate_mass] using sixth_le_mass (frame k) (coordinate k τ z t)

theorem orbit_spacetime_bound (k : ℕ) (τ : ℝ) (z : Fin (count k) → ℂ) (a b : ℝ) :
    AEMeasurable (fun t => radialGradientSixth (orbit k τ z t)) (volume.restrict (Icc a b)) ∧
      (∫⁻ t in Icc a b, (radialGradientSixth (orbit k τ z t))^(1/3:ℝ)) ≤
        (ENNReal.ofReal (mass z^3*frameCost (frame k)))^(1/3:ℝ)*volume (Icc a b) := by
  have cc : Continuous (coordinate k τ z) := continuous_iff_continuousAt.mpr (fun t => (coordinate_equation k τ z t).continuousAt)
  refine ⟨((continuous_gradient_sixth (frame k)).comp cc).aemeasurable,?_⟩
  exact (lintegral_mono fun t => ENNReal.rpow_le_rpow (orbit_gradient_bound k τ z t) (by norm_num)).trans_eq
    (by rw [lintegral_const,Measure.restrict_apply_univ])

theorem orbit_localStrichartz (k : ℕ) (τ : ℝ) (z : Fin (count k) → ℂ) (t₀ T : ℝ) :
    localStrichartz (orbit k τ z) t₀ T := by
  intro a b _ _ _
  obtain ⟨me,bd⟩ := orbit_spacetime_bound k τ z a b
  refine ⟨me,bd.trans_lt ?_⟩
  exact ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top) (isCompact_Icc.measure_lt_top)

#print axioms orbit_spacetime_bound
#print axioms orbit_localStrichartz
end HBL.TypeIIDynamicSelection.QuadraticGalerkinSpacetime
