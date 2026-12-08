import HBL.TypeIIDynamicSelection.PhysicalHessianNormObstruction
import HBL.MonopoleFredholmDecay
import Mathlib.Tactic

/-! A single fixed real input measures the phase on the whole annulus [1,2].
Its physical Hartree response at W is uniformly positive on the annulus. -/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace HBL.TypeIIDynamicSelection.AnnularPhaseDetector
open HBL.Modulation HBL.Modulation.Monopole HBL.Modulation.AffineTail
open PhaseHessianTest

private def output (U : ℝ → ℂ) (r : ℝ) := actualHartreeComplexLinearization U probe r

private def density (x : ℝ) : ℝ := 4 * bubble x ^ 4 * thresholdBump x

private theorem output_eq (U : ℝ → ℂ) {r : ℝ} (hr : 1 ≤ r) :
    output U r =
      (radialHartreePotential (fun x => actualHartreeComplexDensityLinear (U x) (probe x)) r *
        ‖U r‖^2 : ℝ) * U r := by
  have hz : probe r = 0 := by simp [probe, thresholdBump_zero_of_one_le r hr]
  simp [output, actualHartreeComplexLinearization, hz, actualHartreeComplexCubicLinear,
    actualHartreeComplexRealPair, actualHartreeComplexCubic, mul_assoc]

private theorem density_at_bubble (x : ℝ) :
    actualHartreeComplexDensityLinear (bubble x : ℂ) (probe x) = density x := by
  simp only [actualHartreeComplexDensityLinear, actualHartreeComplexRealPair, probe,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, Complex.norm_real,
    Real.norm_eq_abs, sq_abs, density]
  ring

private theorem bubble_lower {x : ℝ} {a : ℝ} (ha : 0 < a)
    (hs : 1+x^2 ≤ a^2) : 1/a ≤ bubble x := by
  have h := (Real.sqrt_le_iff).mpr ⟨ha.le,hs⟩
  unfold bubble
  rw [one_div]
  exact (inv_le_inv₀ ha (Real.sqrt_pos.mpr (by positivity))).mpr h

/-- Lower bound on the physical output, with a constant independent of the
observation point and no assumptions concerning a perturbed background. -/
theorem baseline_lower : ∃ c : ℝ, 0 < c ∧ ∀ r ∈ Icc (1:ℝ) 2,
    c ≤ (output (fun x => (bubble x : ℂ)) r).re := by
  let m := Real.log (4/3:ℝ) / 16
  have hm : 0 < m := div_pos (Real.log_pos (by norm_num)) (by norm_num)
  let J := Ioo (3/8:ℝ) (5/8)
  have hJ : J ⊆ Ioi (0:ℝ) := fun x hx => by
    change 0 < x
    linarith [hx.1]
  have hK : 0 < Real.pi * hartreeKappa := by unfold hartreeKappa; positivity
  refine ⟨(Real.pi*hartreeKappa)*(m/4)*(1/3:ℝ)^3, by positivity, fun r hr => ?_⟩
  have hr0 : 0 < r := by linarith [hr.1]
  let row := fun x : ℝ => x * hartreeRadialLog r x * density x
  have md : Measurable density :=
    (measurable_const.mul (bubble_contDiff_infty.continuous.measurable.pow_const 4)).mul
      thresholdBump.continuous.measurable
  have hd0 (x : ℝ) : 0 ≤ density x := mul_nonneg (by positivity) thresholdBump.nonneg
  have hi : IntegrableOn row (Ioi 0) := (actual_Hartree_bubble_four_potential_domination
    density md (by norm_num : (0:ℝ) ≤ 4) (fun x _ => by
      rw [abs_of_nonneg (hd0 x)]
      exact mul_le_of_le_one_right (by positivity) thresholdBump.le_one) hr0).1
  have hnon : 0 ≤ᵐ[volume.restrict (Ioi (0:ℝ))] row := by
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with x hx
    exact mul_nonneg (mul_nonneg (le_of_lt hx) (hartreeRadialLog_nonneg r x hr0 hx)) (hd0 x)
  have hmin (x : ℝ) (hx : x ∈ J) : m ≤ row x := by
    have hx0 : 0 < x := hJ hx
    have hx1 : x < 1 := by linarith [hx.2]
    have hxR : x < r := hx1.trans_le hr.1
    have hdiv : (4/3:ℝ) ≤ (r+x)/(r-x) := (le_div_iff₀ (sub_pos.mpr hxR)).mpr
      (by linarith [hr.2,hx.1])
    have hlog : Real.log (4/3:ℝ) ≤ hartreeRadialLog r x := by
      unfold hartreeRadialLog
      rw [abs_of_pos (sub_pos.mpr hxR)]
      exact Real.log_le_log (by norm_num) hdiv
    have hone : thresholdBump x = 1 := by
      apply thresholdBump.one_of_mem_closedBall
      change dist x (1/2:ℝ) ≤ 1/8
      rw [Real.dist_eq,abs_le]
      constructor <;> linarith [hx.1,hx.2]
    have hw := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1/2)
      (bubble_lower (by norm_num : (0:ℝ) < 2)
        (by nlinarith [mul_nonneg hx0.le (sub_nonneg.mpr hx1.le)])) 4
    have hd : (1/4:ℝ) ≤ density x := by unfold density; rw [hone]; linarith
    have hm1 := mul_le_mul (show (1/4:ℝ) ≤ x by linarith [hx.1]) hlog
      (Real.log_nonneg (by norm_num)) hx0.le
    have hm2 := mul_le_mul hm1 hd (by norm_num) (mul_nonneg hx0.le (hartreeRadialLog_nonneg r x hr0 hx0))
    dsimp [m,row]
    linarith only [hm2]
  have hjvol : volume.real J = 1/4 := by
    dsimp [J]
    rw [Real.volume_real_Ioo_of_le (by norm_num : (3/8:ℝ) ≤ 5/8)]
    norm_num
  have hmass : m/4 ≤ ∫ x in Ioi (0:ℝ), row x := by
    calc
      m/4 = ∫ _x in J, m := by rw [setIntegral_const, hjvol, smul_eq_mul]; ring
      _ ≤ ∫ x in J, row x := by
        apply setIntegral_mono_on (integrableOn_const (by simp [J,Real.volume_Ioo]))
          (hi.mono_set hJ) measurableSet_Ioo
        exact hmin
      _ ≤ _ := setIntegral_mono_set hi hnon (ae_of_all _ hJ)
  have hp : (Real.pi*hartreeKappa)*(m/4) ≤ radialHartreePotential density r := by
    unfold radialHartreePotential
    apply mul_le_mul _ hmass (by positivity) (by unfold hartreeKappa; positivity)
    apply (le_div_iff₀ hr0).mpr
    nlinarith only [mul_le_mul_of_nonneg_left hr.2 hK.le]
  have hwr := bubble_lower (by norm_num : (0:ℝ) < 3)
    (by nlinarith [mul_le_mul_of_nonneg_left hr.2 hr0.le,hr.2])
  rw [output_eq _ hr.1]
  simp only [density_at_bubble, ← Complex.ofReal_mul,Complex.ofReal_re,Complex.norm_real,
    Real.norm_eq_abs,sq_abs]
  calc
    _ ≤ radialHartreePotential density r * bubble r ^ 3 :=
      mul_le_mul hp (pow_le_pow_left₀ (by norm_num) hwr 3) (by positivity)
        ((by positivity : 0 ≤ (Real.pi*hartreeKappa)*(m/4)).trans hp)
    _ = _ := by ring

/-- This annular phase estimate is independent of the field away from the
observation point. The potential of any real linearized density is real. -/
theorem phase_uniform_bound : ∃ c : ℝ, 0 < c ∧ ∀ (U : ℝ → ℂ) (r : ℝ), r ∈ Icc (1:ℝ) 2 →
    c * |(U r).im| ≤ ‖U r‖ * ‖fieldGap U r‖ := by
  obtain ⟨c,hc,hbase⟩ := baseline_lower
  refine ⟨c,hc,fun U r hr => ?_⟩
  let base := output (fun x => (bubble x : ℂ)) r
  have hreal : base.im = 0 := by
    dsimp [base]
    rw [output_eq _ hr.1, ← Complex.ofReal_mul]
    exact Complex.ofReal_im _
  have hpar : (U r).re * (output U r).im - (U r).im * (output U r).re = 0 := by
    rw [output_eq U hr.1]
    simp only [Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero,
      Complex.mul_re,sub_zero]
    ring
  have hid : ((starRingEnd ℂ (U r)) * (output U r - base)).im = (U r).im * base.re := by
    rw [Complex.mul_im,Complex.conj_re,Complex.conj_im,Complex.sub_im,Complex.sub_re,hreal]
    linarith only [hpar]
  have ht := Complex.abs_im_le_norm ((starRingEnd ℂ (U r)) * (output U r - base))
  rw [hid,abs_mul,abs_of_nonneg (hc.le.trans (hbase r hr)),norm_mul,Complex.norm_conj] at ht
  calc
    _ = |(U r).im| * c := mul_comm _ _
    _ ≤ |(U r).im| * base.re := mul_le_mul_of_nonneg_left (hbase r hr) (abs_nonneg _)
    _ ≤ _ := ht

/-- A genuine radial energy coordinate q represents the classical output z(r)
when the half-line primitive integrates to r·z(r). -/
def Represents (q : ComplexRadialDotH1) (z : ℝ → ℂ) (r : ℝ) : Prop :=
  (∫ x in Ioo (0:ℝ) r, q.1 x) = r * (z r).re ∧
  (∫ x in Ioo (0:ℝ) r, q.2 x) = r * (z r).im

private theorem primitive_bound (q : RadialDotH1) {r : ℝ} (hr : r ∈ Icc (1:ℝ) 2) :
    |∫ x in Ioo (0:ℝ) r, q x| ≤ 2 * ‖q‖ := by
  have hrp : 0 < r := by linarith [hr.1]
  have hmeasure : halfLineMeasure (Ioo (0:ℝ) r) = ENNReal.ofReal r := by
    rw [Measure.restrict_apply measurableSet_Ioo,inter_eq_left.mpr Ioo_subset_Ioi_self,
      Real.volume_Ioo,sub_zero]
  have hf : halfLineMeasure (Ioo (0:ℝ) r) ≠ ⊤ := by rw [hmeasure]; exact ENNReal.ofReal_ne_top
  let v : RadialDotH1 := indicatorConstLp 2 measurableSet_Ioo hf (1:ℝ)
  have hv : ‖v‖ ≤ 2 := by
    dsimp [v]
    rw [norm_indicatorConstLp (by norm_num) (by norm_num),measureReal_def,hmeasure,
      ENNReal.toReal_ofReal hrp.le]
    norm_num
    rw [← Real.sqrt_eq_rpow]
    exact (Real.sqrt_le_iff).mpr ⟨by norm_num,by linarith [hr.2]⟩
  have hid := L2.inner_indicatorConstLp_one measurableSet_Ioo hf q
  change inner ℝ v q = ∫ x, q x ∂((volume.restrict (Ioi (0:ℝ))).restrict (Ioo 0 r)) at hid
  rw [Measure.restrict_restrict_of_subset Ioo_subset_Ioi_self] at hid
  rw [← hid,← Real.norm_eq_abs]
  exact (norm_inner_le_norm (𝕜 := ℝ) v q).trans (mul_le_mul_of_nonneg_right hv (norm_nonneg q))

theorem representation_bound (q : ComplexRadialDotH1) (z : ℝ → ℂ) {r : ℝ} (hr : r ∈ Icc (1:ℝ) 2)
    (hrep : Represents q z r) : ‖z r‖ ≤ 4 * ‖q‖ := by
  obtain ⟨hre,him⟩ := hrep
  have a := primitive_bound q.1 hr
  have b := primitive_bound q.2 hr
  rw [hre,abs_mul,abs_of_nonneg (by linarith [hr.1] : 0 ≤ r)] at a
  rw [him,abs_mul,abs_of_nonneg (by linarith [hr.1] : 0 ≤ r)] at b
  have h1 : ‖q.1‖ ≤ ‖q‖ := le_max_left _ _
  have h2 : ‖q.2‖ ≤ ‖q‖ := le_max_right _ _
  linarith [Complex.norm_le_abs_re_add_abs_im (z r),
    mul_le_mul_of_nonneg_right hr.1 (abs_nonneg (z r).re),
    mul_le_mul_of_nonneg_right hr.1 (abs_nonneg (z r).im)]

/-- Small operator norm forces o(1/s) for the imaginary part uniformly on the
annulus, without assuming a prescribed value, derivative or first phase jet. -/
theorem phase_uniform_fast (U : ℝ → ℝ → ℂ) (H : ℝ → (ComplexRadialDotH1 →L[ℝ] ComplexRadialDotH1))
    (g : ComplexRadialDotH1) (M : ℝ) (hM : 0 ≤ M)
    (hbounded : ∀ᶠ s in atTop, ∀ r ∈ Icc (1:ℝ) 2, ‖U s r‖ ≤ M)
    (hact : ∀ᶠ s in atTop, ∀ r ∈ Icc (1:ℝ) 2, Represents (H s g) (fieldGap (U s)) r)
    (hfast : Tendsto (fun s => s * ‖H s‖) atTop (𝓝 0)) :
    ∃ e : ℝ → ℝ, Tendsto e atTop (𝓝 0) ∧
      ∀ᶠ s in atTop, ∀ r ∈ Icc (1:ℝ) 2, s * |(U s r).im| ≤ e s := by
  obtain ⟨c,hc,hdet⟩ := phase_uniform_bound
  let C := 4 * M * ‖g‖ / c
  refine ⟨fun s => (s * ‖H s‖) * C, by simpa only [zero_mul] using hfast.mul_const C, ?_⟩
  filter_upwards [hbounded,hact,eventually_ge_atTop (0:ℝ)] with s hb ha hs
  intro r hr
  have ho := (representation_bound _ _ hr (ha r hr)).trans
    (mul_le_mul_of_nonneg_left ((H s).le_opNorm g) (by norm_num))
  have hu := (hdet _ _ hr).trans (mul_le_mul (hb r hr) ho (norm_nonneg _) hM)
  calc
    _ ≤ ((s * ‖H s‖) * (4*M*‖g‖))/c := by
      apply (le_div_iff₀ hc).mpr
      nlinarith only [mul_le_mul_of_nonneg_left hu hs]
    _ = _ := by dsimp [C]; ring

#print axioms phase_uniform_bound
#print axioms representation_bound
#print axioms phase_uniform_fast
end HBL.TypeIIDynamicSelection.AnnularPhaseDetector
