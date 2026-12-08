import HBL.TypeIIDynamicSelection.QuadraticPhysicalForcing
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Calculus.Deriv.Slope

/-! Time measurability of the genuine radial Hartree forcing norm, obtained
from measurable forward differences of the physical nonlinearity. -/
noncomputable section
open Filter MeasureTheory Set
open scoped ENNReal Topology InnerProductSpace
namespace HBL.TypeIIDynamicSelection.QuadraticForcingTimeIntegrability
open HBL.Modulation.AffineTail HBL.Modulation.Monopole HBL.TypeIIDynamicSelection.TerminalMassRigidity
open HBL.TypeIIDynamicSelection.QuadraticTypeII HBL.TypeIIDynamicSelection.QuadraticWeakLimit
open HBL.TypeIIDynamicSelection.QuadraticRadialMorrey HBL.TypeIIDynamicSelection.QuadraticPhysicalForcing

private abbrev μ : Measure ℝ := volume.restrict (Ioi 0)
private abbrev N (q : RayL2) := complexRadialHartreeNonlinearity (rayField q)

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

private def step (j : ℕ) : ℝ := 1/((j:ℝ)+1)
private def diff (q : RayL2) (j : ℕ) (r : ℝ) := (step j)⁻¹ • (N q (r+step j) - N q r)
private def D (q : RayL2) (r : ℝ) : ℝ≥0∞ :=
  liminf (fun j => ENNReal.ofReal ((r*‖diff q j r‖)^2)) atTop
private def repNorm (q : RayL2) := Real.sqrt (∫⁻ r, D q r ∂μ).toReal

private theorem measurable_rep {Q : ℝ → RayL2} (hQ : ∀ r : ℝ, Measurable (fun t => energyPrimitive (Q t) r)) :
    Measurable (fun t => repNorm (Q t)) := by
  have hN := joint_N hQ
  have hD : Measurable (fun p : ℝ × ℝ => D (Q p.1) p.2) := by
    apply Measurable.liminf
    intro j
    have hh := hN.comp (measurable_fst.prodMk (measurable_snd.add_const (step j)))
    have hd : Measurable (fun p : ℝ × ℝ => diff (Q p.1) j p.2) := (measurable_const (a:=(step j)⁻¹)).smul (hh.sub hN)
    exact ENNReal.continuous_ofReal.measurable.comp ((measurable_snd.mul hd.norm).pow_const 2)
  exact Real.continuous_sqrt.measurable.comp (hD.lintegral_prod_right' (ν:=μ)).ennreal_toReal

private theorem ae_differentiable {q : RayL2} {M U : ℝ} (hM : 0 < M) (hU : 0 < U)
    (hq : ‖q‖ ≤ M) (hu : ∀ r : ℝ, 0 < r → ‖rayField q r‖ ≤ U) :
    ∀ᵐ r ∂μ, DifferentiableAt ℝ (N q) r := by
  have h (n : ℕ) := (physical_forcing_locally_AC hM hU hq hu (a:=1/((n:ℝ)+1)) (b:=n+1) (by positivity)
    (by apply (div_le_iff₀ (by positivity : (0:ℝ) < n+1)).mpr; nlinarith [sq_nonneg (n:ℝ)])).boundedVariationOn.ae_differentiableAt_of_mem_uIcc
  filter_upwards [ae_restrict_of_ae (s:=Ioi (0:ℝ)) (ae_all_iff.mpr h),
    ae_restrict_mem (μ:=volume) (measurableSet_Ioi (a:=(0:ℝ)))] with r hd hr
  change 0 < r at hr
  obtain ⟨n, hn⟩ := exists_nat_gt (max (1/r) r)
  apply hd n
  apply Icc_subset_uIcc
  constructor
  · apply le_of_lt ((one_div_lt (by positivity) hr).mpr _)
    linarith [le_max_left (1/r) r]
  · linarith [le_max_right (1/r) r]

private theorem norm_rep {q : RayL2} {M U : ℝ} (hM : 0 < M) (hU : 0 < U)
    (hq : ‖q‖ ≤ M) (hu : ∀ r : ℝ, 0 < r → ‖rayField q r‖ ≤ U) : repNorm q = forcingNorm q := by
  have hδ : Tendsto step atTop (𝓝[≠] (0:ℝ)) := tendsto_nhdsWithin_iff.mpr
    ⟨tendsto_one_div_add_atTop_nhds_zero_nat,Eventually.of_forall fun j => (show 0 < step j by unfold step; positivity).ne'⟩
  have hE := (physical_forcing_gradient_L2 hM hU hq hu).1
  have heq : (fun r => D q r) =ᵐ[μ] (fun r => ENNReal.ofReal (forcingEnergy q r)) := by
    filter_upwards [ae_differentiable hM hU hq hu] with r hd
    have hl : Tendsto (fun n => diff q n r) atTop (𝓝 (deriv (N q) r)) := hd.hasDerivAt.tendsto_slope_zero.comp hδ
    exact ((ENNReal.continuous_ofReal.tendsto _).comp (((tendsto_const_nhds (x:=r)).mul hl.norm).pow 2)).liminf_eq
  rw [repNorm,forcingNorm,lintegral_congr_ae heq,← ofReal_integral_eq_lintegral_ofReal hE
    (Eventually.of_forall fun _ => sq_nonneg _),ENNReal.toReal_ofReal (integral_nonneg (fun r => (show 0 ≤ forcingEnergy q r from sq_nonneg _)))]

private theorem bound_from_peak (q : RayL2) (hfin : fieldSupFourth q < ⊤) :
    ∃ U : ℝ, 0 < U ∧ ∀ r : ℝ, 0 < r → ‖rayField q r‖ ≤ U := by
  refine ⟨1+(fieldSupFourth q).toReal,by positivity,?_⟩
  intro r hr
  have h := le_iSup (fun s : Ioi (0:ℝ) => ‖rayField q s‖ₑ^4) (⟨r,hr⟩ : Ioi (0:ℝ))
  have hv := ENNReal.toReal_mono hfin.ne h
  change (‖rayField q r‖ₑ^4).toReal ≤ (fieldSupFourth q).toReal at hv
  rw [ENNReal.toReal_pow,toReal_enorm] at hv
  by_cases h1 : ‖rayField q r‖ ≤ 1
  · linarith [ENNReal.toReal_nonneg (a:=fieldSupFourth q)]
  · have hpow : ‖rayField q r‖ ≤ ‖rayField q r‖^4 := le_self_pow₀ (le_of_not_ge h1) (by decide)
    linarith

private def probeBox (r : ℝ) : RayL2 := indicatorConstLp 2 (s := Ioc (0:ℝ) r) measurableSet_Ioc
  (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top) (1:ℂ)
private theorem probeBox_inner (q : RayL2) (r : ℝ) : ⟪probeBox r,q⟫_ℂ = energyPrimitive q r :=
  L2.inner_indicatorConstLp_one measurableSet_Ioc _ _

/-- Actual Lebesgue integrability of the spatial L² gradient norm in time.
Weak continuity of the given energy trajectory on this time window supplies all measurability. -/
theorem local_forcing_norm_integrable {Q : ℝ → RayL2} {t₀ T M a b : ℝ} (hM : 0 < M)
    (henergy : ∀ t ∈ Ioo t₀ T, ‖Q t‖ ≤ M) (hS : localStrichartz Q t₀ T)
    (ha : t₀ < a) (hab : a < b) (hb : b < T)
    (hw : ∀ w : RayL2, ContinuousOn (fun t => ⟪w,Q t⟫_ℂ) (Icc a b)) :
    IntegrableOn (fun t => forcingNorm (Q t)) (Icc a b) := by
  let s (t : ℝ) := max a (min t b)
  have hs : Continuous s := continuous_const.max (continuous_id.min continuous_const)
  have hm (t : ℝ) : s t ∈ Icc a b := ⟨le_max_left _ _,max_le hab.le (min_le_right _ _)⟩
  have hi (t : ℝ) (ht : t ∈ Icc a b) : s t = t := by dsimp [s]; rw [min_eq_left ht.2,max_eq_right ht.1]
  have hQ (r : ℝ) : Measurable (fun t => energyPrimitive (Q (s t)) r) := by
    simp_rw [← probeBox_inner]
    exact ((hw _).comp_continuous hs hm).measurable
  have hgood := ae_lt_top' ((hS a b ha hab hb).1.pow_const (1/3:ℝ)) (hS a b ha hab hb).2.ne
  have hmeas : AEStronglyMeasurable (fun t => forcingNorm (Q t)) (volume.restrict (Icc a b)) := by
    apply (measurable_rep hQ).aestronglyMeasurable.congr
    filter_upwards [hgood,ae_restrict_mem (μ:=volume) (measurableSet_Icc (a:=a) (b:=b))] with t hgf ht
    have he := henergy t ⟨ha.trans_le ht.1,ht.2.trans_lt hb⟩
    have hpeak := (fieldSupFourth_bound hM he).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hgf)
    obtain ⟨U,hU,hu⟩ := bound_from_peak _ hpeak
    change repNorm (Q (s t)) = _
    rw [hi t ht]
    exact norm_rep hM hU he hu
  refine ⟨hmeas,?_⟩
  change (∫⁻ t in Icc a b, ‖forcingNorm (Q t)‖ₑ) < ⊤
  have fnn (t : ℝ) : 0 ≤ forcingNorm (Q t) := Real.sqrt_nonneg _
  simpa only [← ofReal_norm,Real.norm_of_nonneg (fnn _)] using
    local_forcing_norm_lintegral hM henergy hS ha hab hb

#print axioms local_forcing_norm_integrable
end HBL.TypeIIDynamicSelection.QuadraticForcingTimeIntegrability
