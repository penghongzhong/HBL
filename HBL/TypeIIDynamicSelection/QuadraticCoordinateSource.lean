import HBL.TypeIIDynamicSelection.QuadraticLinearEnergy
import HBL.TypeIIDynamicSelection.QuadraticEnergyForcing
import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable
import Mathlib.Analysis.Calculus.Deriv.Slope

/-! Bochner-integrability in time of the actual spatial derivative of the
Hartree nonlinearity in the radial energy coordinate. -/
noncomputable section
open Filter MeasureTheory Set
open scoped ENNReal Topology InnerProductSpace
namespace HBL.TypeIIDynamicSelection.QuadraticCoordinateSource
open HBL.Modulation.AffineTail HBL.Modulation.Monopole HBL.TypeIIDynamicSelection.TerminalMassRigidity
open HBL.TypeIIDynamicSelection.QuadraticTypeII HBL.TypeIIDynamicSelection.QuadraticWeakLimit
open HBL.TypeIIDynamicSelection.QuadraticRadialMorrey HBL.TypeIIDynamicSelection.QuadraticPhysicalForcing
open HBL.TypeIIDynamicSelection.QuadraticEnergyForcing HBL.TypeIIDynamicSelection.QuadraticLinearEnergy
private abbrev μ : Measure ℝ := volume.restrict (Ioi 0)
private abbrev N (q : RayL2) := complexRadialHartreeNonlinearity (rayField q)
private def pos (q : RayL2) := (Ioi (0:ℝ)).indicator (coordSource q)

open Classical in
def source (q : RayL2) : RayL2 := if h : MemLp (pos q) 2 volume then h.toLp _ else 0

private theorem coord_mem {q : RayL2} {M U : ℝ} (hM : 0<M) (hU : 0<U) (hq : ‖q‖ ≤ M)
    (hu : ∀ r : ℝ, 0<r → ‖rayField q r‖ ≤ U) : MemLp (pos q) 2 volume := by
  change MemLp ((Ioi (0:ℝ)).indicator (coordSource q)) 2 volume
  apply (memLp_indicator_iff_restrict (μ:=volume) (p:=2) (f:=coordSource q) (s:=Ioi (0:ℝ)) (by
    first | exact measurableSet_Ioi.nullMeasurableSet | exact measurableSet_Ioi)).mpr
  exact (memLp_two_iff_integrable_sq_norm (measurable_deriv _).aestronglyMeasurable).mpr
    (physical_coordinate_source_L2 hM hU hq hu).1

private theorem source_ae {q : RayL2} (hm : MemLp (pos q) 2 volume) :
    ⇑(source q) =ᵐ[volume] pos q := by
  simp only [source,dite_eq_left hm]
  exact hm.coeFn_toLp

/-- On every spatially bounded time slice the vector is represented by the
actual derivative, extended by zero to nonpositive radii. -/
theorem source_eq_coordinate {q : RayL2} {M U : ℝ} (hM : 0<M) (hU : 0<U) (hq : ‖q‖ ≤ M)
    (hu : ∀ r : ℝ, 0<r → ‖rayField q r‖ ≤ U) :
    ⇑(source q) =ᵐ[volume] (Ioi (0:ℝ)).indicator (coordSource q) := source_ae (coord_mem hM hU hq hu)

private def peak (q : RayL2) := Real.sqrt (Real.sqrt (1+(fieldSupFourth q).toReal))
private theorem peak_pos (q : RayL2) : 0 < peak q := by unfold peak; positivity
private theorem peak_pow (q : RayL2) : peak q ^4 = 1+(fieldSupFourth q).toReal := by
  rw [show 4 = 2*2 by decide,pow_mul,peak,Real.sq_sqrt (Real.sqrt_nonneg _),Real.sq_sqrt (by positivity)]
private theorem peak_dom {q : RayL2} (hfin : fieldSupFourth q ≠ ⊤) {r : ℝ} (hr : 0<r) :
    ‖rayField q r‖ ≤ peak q := by
  have h := le_iSup (fun s : Ioi (0:ℝ) => ‖rayField q s‖ₑ^4) (⟨r,hr⟩ : Ioi (0:ℝ))
  have hv := ENNReal.toReal_mono hfin h
  change (‖rayField q r‖ₑ^4).toReal ≤ (fieldSupFourth q).toReal at hv
  rw [ENNReal.toReal_pow,toReal_enorm] at hv
  by_contra! hgt
  have hbad := pow_lt_pow_left₀ hgt (peak_pos q).le (by decide : (4:ℕ) ≠ 0)
  rw [peak_pow] at hbad
  linarith

theorem source_norm_bound {q : RayL2} {M : ℝ} (hM : 0<M) (hq : ‖q‖ ≤ M) :
    ‖source q‖ₑ ≤ ENNReal.ofReal ((1+Real.sqrt coordConstantSq)*M^3) * (1+fieldSupFourth q) := by
  let D := (1+Real.sqrt coordConstantSq)*M^3
  have hD : 0 < D := by unfold D; positivity
  by_cases hfin : fieldSupFourth q = ⊤
  · simp [hfin,ENNReal.mul_top,ne_of_gt (ENNReal.ofReal_pos.mpr hD),D] at *
  have hu : ∀ r : ℝ, 0<r → ‖rayField q r‖ ≤ peak q := fun _ hr => peak_dom hfin hr
  have hm := coord_mem hM (peak_pos q) hq hu
  have id : ‖source q‖^2 = ∫ r in Ioi (0:ℝ), ‖coordSource q r‖^2 := by
    rw [← real_inner_self_eq_norm_sq,L2.inner_def,← integral_indicator measurableSet_Ioi]
    apply integral_congr_ae
    filter_upwards [source_ae hm] with r hr
    rw [hr]
    by_cases h : r ∈ Ioi (0:ℝ)
    · simp only [pos,indicator_of_mem h,real_inner_self_eq_norm_sq]
    · simp [pos,Set.indicator,h]
  have hs := id.le.trans (physical_coordinate_source_L2 hM (peak_pos q) hq hu).2
  have hpos : 0 ≤ coordConstantSq := by unfold coordConstantSq forcingConstantSq; positivity
  have hnorm : ‖source q‖ ≤ Real.sqrt coordConstantSq*M^3*(peak q)^4 := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,mul_pow,Real.sq_sqrt hpos]
    convert hs using 1
    ring
  rw [peak_pow] at hnorm
  have ht : ‖source q‖ ≤ D*(1+(fieldSupFourth q).toReal) := by
    dsimp [D]
    nlinarith only [hnorm,mul_nonneg (show 0 ≤ M^3 by positivity) (show 0 ≤ 1+(fieldSupFourth q).toReal by positivity)]
  have he := ENNReal.ofReal_le_ofReal ht
  simpa only [ENNReal.ofReal_mul hD.le,ENNReal.ofReal_add zero_le_one ENNReal.toReal_nonneg,ENNReal.ofReal_one,
    ENNReal.ofReal_toReal hfin,ofReal_norm] using he

private theorem joint_N {Q : ℝ → RayL2} (hQ : ∀ r : ℝ, Measurable (fun t => energyPrimitive (Q t) r)) :
    Measurable (fun p : ℝ × ℝ => N (Q p.1) p.2) := by
  have hF : Measurable (fun p : ℝ × ℝ => energyPrimitive (Q p.1) p.2) :=
    (measurable_uncurry_of_continuous_of_measurable (u:=fun r t => energyPrimitive (Q t) r)
      (fun t => continuous_primitive (Q t)) hQ).comp measurable_swap
  have hU : Measurable (fun p : ℝ × ℝ => rayField (Q p.1) p.2) :=
    hF.div (Complex.continuous_ofReal.measurable.comp measurable_snd)
  have hUy : Measurable (fun p : (ℝ × ℝ) × ℝ => rayField (Q p.1.1) p.2) :=
    hU.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
  have hd : Measurable (fun p : (ℝ × ℝ) × ℝ => p.2 * hartreeRadialLog p.1.2 p.2 * ‖rayField (Q p.1.1) p.2‖^4) := by
    unfold hartreeRadialLog
    fun_prop
  have hp : Measurable (fun p : ℝ × ℝ => radialHartreePotential (fun y => ‖rayField (Q p.1) y‖^4) p.2) :=
    (measurable_const.div measurable_snd).mul (hd.stronglyMeasurable.integral_prod_right' (ν:=μ)).measurable
  exact ((Complex.continuous_ofReal.measurable.comp hp).mul (Complex.continuous_ofReal.measurable.comp
    (hU.norm.pow_const 2))).mul hU

private def probeBox (r : ℝ) : RayL2 := indicatorConstLp 2 (s := Ioc (0:ℝ) r) measurableSet_Ioc
  (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top) (1:ℂ)
private theorem probeBox_inner (q : RayL2) (r : ℝ) : ⟪probeBox r,q⟫_ℂ = energyPrimitive q r :=
  L2.inner_indicatorConstLp_one measurableSet_Ioc _ _

private def d (n : ℕ) : ℝ := 1/((n:ℝ)+1)
private def V (q : RayL2) (r : ℝ) := r • N q r
private def R (q : RayL2) (r : ℝ) : ℂ := limUnder atTop
    (fun n : ℕ => (d n)⁻¹ • (V q (r+d n)-V q r))

private theorem joint_R {Q : ℝ → RayL2} (hQ : ∀ r : ℝ, Measurable (fun t => energyPrimitive (Q t) r)) :
    Measurable (fun p : ℝ × ℝ => R (Q p.1) p.2) := by
  have hV : Measurable (fun p : ℝ × ℝ => V (Q p.1) p.2) := measurable_snd.smul (joint_N hQ)
  apply StronglyMeasurable.measurable
  apply StronglyMeasurable.limUnder (l:=atTop)
  intro n
  have hh := hV.comp (measurable_fst.prodMk (measurable_snd.add_const (d n)))
  exact ((measurable_const (a:=(d n)⁻¹)).smul (hh.sub hV)).stronglyMeasurable

private theorem eq_R {q : RayL2} {M : ℝ} (hM : 0<M) (hq : ‖q‖ ≤ M) (hfin : fieldSupFourth q ≠ ⊤) :
    ⇑(source q) =ᵐ[volume] (Ioi (0:ℝ)).indicator (R q) := by
  have hu : ∀ r : ℝ, 0<r → ‖rayField q r‖ ≤ peak q := fun _ hr => peak_dom hfin hr
  apply (source_ae (coord_mem hM (peak_pos q) hq hu)).trans
  apply (ae_eq_restrict_iff_indicator_ae_eq measurableSet_Ioi).mp
  have hδ : Tendsto d atTop (𝓝[≠] (0:ℝ)) := tendsto_nhdsWithin_iff.mpr
    ⟨tendsto_one_div_add_atTop_nhds_zero_nat,Eventually.of_forall fun j => (show 0 < d j by unfold d; positivity).ne'⟩
  filter_upwards [ae_force_differentiable hM (peak_pos q) hq hu] with r hr
  have hd : DifferentiableAt ℝ (V q) r := differentiableAt_id.smul hr
  exact (hd.hasDerivAt.tendsto_slope_zero.comp hδ).limUnder_eq.symm

/-- The actual positive-radius forcing (rN)' is a Bochner L¹-in-time,
L²-in-space vector on each compact window of the original trajectory. -/
theorem local_coordinate_source_integrable {Q : ℝ → RayL2} {t₀ T M a b : ℝ} (hM : 0<M)
    (henergy : ∀ t ∈ Ioo t₀ T, ‖Q t‖ ≤ M) (hS : localStrichartz Q t₀ T)
    (ha : t₀ < a) (hab : a < b) (hb : b < T)
    (hw : ∀ w : RayL2, ContinuousOn (fun t => ⟪w,Q t⟫_ℂ) (Icc a b)) :
    IntegrableOn (fun t => source (Q t)) (Icc a b) := by
  let s (t : ℝ) := max a (min t b)
  have hs : Continuous s := continuous_const.max (continuous_id.min continuous_const)
  have hm (t : ℝ) : s t ∈ Icc a b := ⟨le_max_left _ _,max_le hab.le (min_le_right _ _)⟩
  have hi (t : ℝ) (ht : t ∈ Icc a b) : s t = t := by dsimp [s]; rw [min_eq_left ht.2,max_eq_right ht.1]
  have hQ (r : ℝ) : Measurable (fun t => energyPrimitive (Q (s t)) r) := by
    simp_rw [← probeBox_inner]
    exact ((hw _).comp_continuous hs hm).measurable
  have good := ae_lt_top' ((hS a b ha hab hb).1.pow_const (1/3:ℝ)) (hS a b ha hab hb).2.ne
  constructor
  · have : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨by norm_num⟩
    apply stronglyMeasurable_of_scalar_tests
    intro w
    have hR : Measurable (fun p : ℝ × ℝ => (Ioi (0:ℝ)).indicator (R (Q (s p.1))) p.2) := by
      exact (joint_R hQ).ite (measurableSet_Ioi.preimage measurable_snd) measurable_const
    have ht := (((Lp.stronglyMeasurable w).comp_measurable measurable_snd).inner (𝕜:=ℝ) hR.stronglyMeasurable).integral_prod_right' (ν:=volume)
    apply ht.aestronglyMeasurable.congr
    filter_upwards [good,ae_restrict_mem (μ:=volume) (measurableSet_Icc (a:=a) (b:=b))] with t hg ht
    have en := henergy t ⟨ha.trans_le ht.1,ht.2.trans_lt hb⟩
    have fin := (fieldSupFourth_bound hM en).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hg)
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [eq_R hM en fin.ne] with r hr
    simp only [Function.comp_apply,hi t ht,hr]
  · change (∫⁻ t in Icc a b, ‖source (Q t)‖ₑ) < ⊤
    calc
      _ ≤ ∫⁻ t in Icc a b, ENNReal.ofReal ((1+Real.sqrt coordConstantSq)*M^3)*(1+fieldSupFourth (Q t)) := by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem (measurableSet_Icc (a:=a) (b:=b))] with t ht
        exact source_norm_bound hM (henergy t ⟨ha.trans_le ht.1,ht.2.trans_lt hb⟩)
      _ < ⊤ := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,lintegral_add_left measurable_const]
        exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
          (ENNReal.add_lt_top.mpr ⟨by simp,local_peak_fourth_integral hM henergy hS ha hab hb⟩)

/-- The representative identity holds at almost every time of each compact
Strichartz window. The exceptional time slices do not enter the Bochner source. -/
theorem ae_source_eq_coordinate {Q : ℝ → RayL2} {t₀ T M a b : ℝ} (hM : 0<M)
    (henergy : ∀ t ∈ Ioo t₀ T, ‖Q t‖ ≤ M) (hS : localStrichartz Q t₀ T)
    (ha : t₀ < a) (hab : a < b) (hb : b < T) :
    ∀ᵐ t ∂volume.restrict (Icc a b), ⇑(source (Q t)) =ᵐ[volume] (Ioi (0:ℝ)).indicator (coordSource (Q t)) := by
  have good := ae_lt_top' ((hS a b ha hab hb).1.pow_const (1/3:ℝ)) (hS a b ha hab hb).2.ne
  filter_upwards [good,ae_restrict_mem (μ:=volume) (measurableSet_Icc (a:=a) (b:=b))] with t hg ht
  have en := henergy t ⟨ha.trans_le ht.1,ht.2.trans_lt hb⟩
  have fin := (fieldSupFourth_bound hM en).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hg)
  exact source_eq_coordinate hM (peak_pos _) en (fun _ hr => peak_dom fin.ne hr)

#print axioms ae_source_eq_coordinate
#print axioms local_coordinate_source_integrable
end HBL.TypeIIDynamicSelection.QuadraticCoordinateSource
