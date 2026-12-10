import HBL.V7.Original28Primitive
import HBL.V7.Original20QuantitativeAffine
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import HBL.MonopoleProfileEquation
import HBL.V7.DotItem19.Item19GreenSecondDerivative
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff
namespace HBL.V7.Item28
open HBL.Modulation.AffineTail HBL.Modulation.Monopole HBL.L2Kernel
open HBL.V7.Item19 HBL.V7.DirichletWeakSecondDerivative

structure Cutoff (χ : Row) : Prop where
  smooth : ContDiff ℝ 2 χ
  near : ∀ x ≤ 1, χ x = 0
  far : ∀ x ≥ 2, χ x = 1

def clip (χ f : Row) (x : ℝ) := χ x * f x

theorem PL.clip_smooth {χ f : Row} {a : ℝ} (hf : PL a f) (hχ : Cutoff χ) :
    ContDiff ℝ 2 (clip χ f) := by
  apply contDiff_iff_contDiffAt.2
  intro x
  by_cases hx : 0 < x
  · exact hχ.smooth.contDiffAt.mul (hf.smooth hx)
  · apply (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq
    filter_upwards [gt_mem_nhds (show x < 1 by linarith)] with y hy
    simp [clip,hχ.near y hy.le]

theorem Cutoff.eq_far {χ : Row} (hχ : Cutoff χ) (f : Row) {x : ℝ} (hx : 2 < x) :
    clip χ f =ᶠ[𝓝 x] f := by
  filter_upwards [lt_mem_nhds hx] with y hy
  simp [clip,hχ.far y hy.le]

theorem w_add {f g : Row} {s : ℝ} (hf : InWeightedL2 s f) (hg : InWeightedL2 s g) :
    InWeightedL2 s (fun x => f x + g x) := by
  unfold InWeightedL2 at *
  convert hf.add hg using 1
  funext x
  simp only [Pi.add_apply,mul_add]

theorem w_scale {f : Row} {s : ℝ} (c : ℝ) (hf : InWeightedL2 s f) :
    InWeightedL2 s (fun x => c * f x) := by
  unfold InWeightedL2 at *
  convert hf.const_mul c using 1
  funext x
  ring

theorem w_zero (s : ℝ) : InWeightedL2 s (fun _ => 0) := by
  simpa only [InWeightedL2,mul_zero] using
    (MemLp.zero' (μ := halfLineMeasure) (p := 2) (ε := ℝ))

theorem w_mono {f : Row} {s t : ℝ} (hst : s ≤ t) (hf : InWeightedL2 t f) :
    InWeightedL2 s f := by
  unfold InWeightedL2 at *
  apply MemLp.of_le hf
  · let g := fun x => affineJapaneseWeight s x * affineJapaneseDecay t x
    have hc : Continuous g :=
      (affineJapaneseWeight_continuous s).mul (affineJapaneseDecay_continuous t)
    have he : (fun x => affineJapaneseWeight s x * f x) =
        (fun x => g x * (affineJapaneseWeight t x * f x)) := by
      funext x
      unfold g
      rw [mul_assoc, ← mul_assoc (affineJapaneseDecay _ _)]
      unfold affineJapaneseDecay affineJapaneseWeight
      rw [← Real.rpow_add (by positivity : 0 < 1+x^2),
        show -t/2+t/2=0 by ring, Real.rpow_zero, one_mul]
    rw [he]
    exact hc.aestronglyMeasurable.mul hf.aestronglyMeasurable
  · filter_upwards with x
    change ‖affineJapaneseWeight s x * f x‖ ≤ _
    rw [norm_mul,norm_mul]
    unfold affineJapaneseWeight
    rw [Real.norm_of_nonneg (by positivity : 0 ≤ (1+x^2)^(s/2)),
      Real.norm_of_nonneg (by positivity : 0 ≤ (1+x^2)^(t/2))]
    exact mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_exponent_le (by nlinarith [sq_nonneg x]) (by linarith))
      (norm_nonneg _)

theorem power_weighted {χ : Row} (hχ : Cutoff χ) {a : ℝ} (ha : a < 3/2) (l : ℕ) :
    InWeightedL2 (-2) (clip χ (mon a l)) := by
  have hc := (affineJapaneseWeight_continuous (-2)).mul ((PL.atom (a:=a) l).clip_smooth hχ).continuous
  apply (memLp_two_iff_integrable_sq hc.aestronglyMeasurable.restrict).2
  obtain ⟨e,he,he'⟩ := exists_between (show 0 < 3/2 - a by linarith)
  have hb : ∀ᶠ x : ℝ in atTop, |Real.log x ^ l| ≤ x ^ e := by
    filter_upwards [(isLittleO_log_rpow_rpow_atTop l he).bound (by norm_num : (0:ℝ) < 1),
      eventually_gt_atTop 0] with x h hx
    simpa only [Real.rpow_natCast, one_mul, Real.norm_eq_abs,
      abs_of_nonneg (Real.rpow_nonneg hx.le e)] using h
  obtain ⟨R,hR⟩ := eventually_atTop.1 (hb.and (eventually_ge_atTop 2))
  have hr : 0 < R := lt_of_lt_of_le (by norm_num) (hR R le_rfl).2
  rw [← Ioc_union_Ioi_eq_Ioi hr.le]
  refine IntegrableOn.union ((hc.pow 2).integrableOn_Icc.mono_set Ioc_subset_Icc_self) ?_
  have hd := integrableOn_Ioi_rpow_of_lt (a := (a+e-2)*2) (by linarith) hr
  refine Integrable.mono' hd (hc.pow 2).aestronglyMeasurable.restrict ?_
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with x hx
  obtain ⟨h₁,h₂⟩ := hR x (mem_Ioi.mp hx).le
  have hp : 0 < x := hr.trans (mem_Ioi.mp hx)
  change ‖(affineJapaneseWeight (-2) x * clip χ (mon a l) x)^2‖ ≤ x ^ ((a+e-2)*2)
  rw [Real.norm_of_nonneg (sq_nonneg _),Real.rpow_mul hp.le,Real.rpow_two,← sq_abs,
    clip,hχ.far x h₂,one_mul,mon,abs_mul,abs_mul,
    abs_of_nonneg (by unfold affineJapaneseWeight; positivity : 0 ≤ affineJapaneseWeight (-2) x),
    abs_of_nonneg (Real.rpow_nonneg hp.le a)]
  apply pow_le_pow_left₀ (by unfold affineJapaneseWeight; positivity)
  calc
    _ ≤ (x^2)⁻¹ * (x^a * x^e) := by
      unfold affineJapaneseWeight
      rw [show (-2:ℝ)/2=-1 by norm_num,Real.rpow_neg_one]
      exact mul_le_mul (inv_anti₀ (by positivity : 0 < x^2) (by linarith : x^2 ≤ 1+x^2))
        (mul_le_mul_of_nonneg_left h₁ (by positivity)) (by positivity) (by positivity)
    _ = x ^ (a+e-2) := by
      rw [← Real.rpow_add hp, Real.rpow_sub hp,Real.rpow_two]
      ring

theorem PL.weighted {χ f : Row} (hχ : Cutoff χ) {a : ℝ} (ha : a < 3/2) (hf : PL a f) :
    InWeightedL2 (-2) (clip χ f) := by
  induction hf with
  | atom l => exact power_weighted hχ ha l
  | add _ _ ih jh =>
    convert w_add ih jh using 1
    funext x
    simp only [clip,mul_add]
  | scale c _ ih =>
    convert w_scale c ih using 1
    funext x
    unfold clip
    ring

#print axioms w_mono
#print axioms PL.weighted
end HBL.V7.Item28

noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff
namespace HBL.V7.Item28
open HBL.Modulation.AffineTail HBL.Modulation.Monopole HBL.L2Kernel
open HBL.V7.Item19 HBL.V7.DirichletWeakSecondDerivative

/-- Fix a free inverse for each basis element, independent of the amplitudes. -/
def P (a : ℝ) (l : ℕ) : Row := Classical.choose ((PL.atom (a:=a) l).free)

theorem basis (a : ℝ) (l : ℕ) : PL (a+2) (P a l) ∧
    ∀ x, 0 < x → -deriv (deriv (P a l)) x = mon a l x :=
  Classical.choose_spec ((PL.atom (a:=a) l).free)

structure Good (f b : Row) : Prop where
  source : Continuous f
  profile : ContDiff ℝ 2 b
  weighted : InWeightedL2 (-2) b
  free : ∀ x : ℝ, 2 < x → -deriv (deriv b) x = f x

theorem good_one {χ : Row} (hχ : Cutoff χ) {a : ℝ} (ha : a < -1/2) (l : ℕ) (c : ℝ) :
    Good (fun x => c*clip χ (mon a l) x) (fun x => c*clip χ (P a l) x) := by
  have hp := (basis a l).1
  refine ⟨continuous_const.mul ((PL.atom l).clip_smooth hχ).continuous,
    contDiff_const.mul (hp.clip_smooth hχ), w_scale c (hp.weighted hχ (by linarith)), ?_⟩
  intro x hx
  have he := hχ.eq_far (P a l) hx
  rw [deriv_const_mul_field',deriv_const_mul_field,he.deriv.deriv.eq_of_nhds,
    (hχ.eq_far (mon a l) hx).eq_of_nhds,← mul_neg,(basis a l).2 x (by linarith)]

theorem Good.add {f g b d : Row} (u : Good f b) (v : Good g d) :
    Good (fun t => f t + g t) (fun t => b t + d t) := by
  refine ⟨u.source.add v.source, u.profile.add v.profile, w_add u.weighted v.weighted, ?_⟩
  have hd : deriv (fun t => b t + d t) = fun t => deriv b t + deriv d t := by
    funext x
    exact (((u.profile.differentiable (by norm_num)) x).hasDerivAt.add
      ((v.profile.differentiable (by norm_num)) x).hasDerivAt).deriv
  intro x hx
  have h1 := (u.profile.deriv' (n:=1)).differentiable (by norm_num) x
  have h2 := (v.profile.deriv' (n:=1)).differentiable (by norm_num) x
  have hsum : deriv (fun t => deriv b t + deriv d t) x =
      deriv (deriv b) x + deriv (deriv d) x := (h1.hasDerivAt.add h2.hasDerivAt).deriv
  rw [hd,hsum,← u.free x hx,← v.free x hx]
  ring

variable {ι : Type*}

def rows (S : Finset ι) (χ : Row) (a : ι → ℝ) (l : ι → ℕ) (c : ι → ℝ)
    (p : ℝ → ℕ → Row) (x : ℝ) := ∑ i ∈ S, c i*clip χ (p (a i) (l i)) x

theorem finite_rows {χ : Row} (hχ : Cutoff χ) (S : Finset ι)
    (a : ι → ℝ) (l : ι → ℕ) (c : ι → ℝ) (ha : ∀ i ∈ S, a i < -1/2) :
    Good (rows S χ a l c mon) (rows S χ a l c P) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    unfold rows
    simp only [Finset.sum_empty]
    exact ⟨continuous_const,contDiff_const,w_zero _,fun x _ => by simp⟩
  | @insert i S hi ih =>
    have h := (good_one hχ (ha i (Finset.mem_insert_self _ _)) (l i) (c i)).add
      (ih (fun j hj => ha j (Finset.mem_insert_of_mem hj)))
    unfold rows
    simpa only [rows,Finset.sum_insert hi] using h

theorem Good.residual {f b : Row} (h : Good f b) (ch : HartreeChannel) :
    InWeightedL2 2 (fun x => f x - channelApply ch b x) := by
  have hc := ((h.profile.deriv' (n:=1)).deriv' (n:=0)).continuous
  have he : InWeightedL2 2 (fun x => f x + deriv (deriv b) x) := by
    refine general_weighted_source_of_tail 2 2 (by norm_num) _ _ (h.source.add hc)
      continuous_const (w_zero 2) ?_
    intro x hx
    rw [← h.free x hx,neg_add_cancel]
  convert actual_poisson_source_weighted ch 2 le_rfl b _ h.weighted he using 1
  funext x
  cases ch <;> simp only [channelApply,hMinusApply,hPlusApply,channelPoissonSource] <;> ring

theorem residual {χ : Row} (hχ : Cutoff χ) (S : Finset ι)
    (a : ι → ℝ) (l : ι → ℕ) (c : ι → ℝ) (ha : ∀ i ∈ S, a i < -1/2)
    (ch : HartreeChannel) {s : ℝ} (hs : s ≤ 2) {g : Row} (hg : InWeightedL2 s g) :
    InWeightedL2 s (fun x => (g x + rows S χ a l c mon x) -
      channelApply ch (rows S χ a l c P) x) := by
  simp only [add_sub_assoc]
  exact w_add hg (w_mono hs ((finite_rows hχ S a l c ha).residual ch))

#print axioms basis
#print axioms finite_rows
#print axioms Good.residual
#print axioms residual
end HBL.V7.Item28

noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff
namespace HBL.V7.Item28
open HBL.Modulation.AffineTail HBL.Modulation.Monopole HBL.L2Kernel
open HBL.V7.Item19 HBL.V7.DirichletWeakSecondDerivative HBL.V7.Item20

theorem split_row (r t : ℝ) (b q h : Row)
    (ib : Integrable (fun x => hartreeKernel r x*b x) halfLineMeasure)
    (iq : Integrable (fun x => hartreeKernel r x*q x) halfLineMeasure)
    (ih : Integrable (fun x => hartreeKernel r x*h x) halfLineMeasure) :
    nonlocalApply (fun x => b x+t*q x+h x) r =
      nonlocalApply b r+t*nonlocalApply q r+nonlocalApply h r := by
  have he : (fun x => hartreeKernel r x*(b x+t*q x+h x)) =
      (fun x => hartreeKernel r x*b x+t*(hartreeKernel r x*q x)+hartreeKernel r x*h x) := by
    funext x
    ring
  have it : Integrable (fun x => t*(hartreeKernel r x*q x)) halfLineMeasure :=
    iq.const_mul t
  have ibt : Integrable (fun x => hartreeKernel r x*b x+t*(hartreeKernel r x*q x))
      halfLineMeasure := ib.add it
  unfold halfLineMeasure at ib it ibt ih
  unfold nonlocalApply
  rw [he, integral_add ibt ih, integral_add ib it, integral_const_mul]

theorem assemble (ch : HartreeChannel) (s R t : ℝ) (hs : 3/2 < s) (hs' : s < 2)
    (hR : 2 ≤ R) (q b h F : Row) (hq : ContDiff ℝ ∞ q) (hfar : ∀ x > R, q x = x)
    (hb : ContDiff ℝ 2 b) (hw : InWeightedL2 (-2) b)
    (hz : ZeroSlopeDirichlet h) (hh : InWeightedL2 (-s) h)
    (ht : ExactPhysicalTails s h (channelPoissonSource ch h
      (fun r => F r - channelApply ch b r - t*channelApply ch q r))) :
    channelApply ch (fun r => b r + t*q r + h r) =ᵐ[halfLineMeasure] F := by
  let g := channelPoissonSource ch h
    (fun r => F r - channelApply ch b r - t*channelApply ch q r)
  have hi : Integrable g halfLineMeasure :=
    (physical_source_integrable_and_first_moment s hs g ht.1).1
  have hd : deriv h = deriv (physicalGreen g) := by
    funext r
    exact (ht.2.2.1 r).trans (physicalGreen_hasDerivAt g hi r).deriv.symm
  have hd2 : ∀ᵐ r ∂halfLineMeasure, HasDerivAt (deriv h) (-g r) r := by
    rw [hd]
    exact physicalGreen_second_deriv g hi
  have hq2 : ContDiff ℝ 2 q := hq.of_le (by simp)
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi, hd2] with r hr hd'
  have hd1 : deriv (fun x => b x + t*q x + h x) =ᶠ[𝓝 r]
      (fun x => deriv b x + t*deriv q x + deriv h x) := by
    filter_upwards [Ioi_mem_nhds hr] with x hx
    exact ((((hb.differentiable (by norm_num) x).hasDerivAt).add
      ((hq2.differentiable (by norm_num) x).hasDerivAt.const_mul t)).add
      ((hz.diff x hx).differentiableAt (Ioi_mem_nhds hx)).hasDerivAt).deriv
  have hdd := hd1.deriv_eq.trans
    ((((hb.deriv' (n:=1)).differentiable (by norm_num) r).hasDerivAt.add
      (((hq2.deriv' (n:=1)).differentiable (by norm_num) r).hasDerivAt.const_mul t)).add hd').deriv
  have hn := split_row r t b q h
    (nonlocalApply_integrable_of_weighted_memLp b (dress_memLp 2 le_rfl b hw) (le_of_lt hr))
    (nonlocalApply_integrable_of_weighted_memLp q
      (general_affine_conjugate_memLp q hq.continuous R hR hfar) (le_of_lt hr))
    (nonlocalApply_integrable_of_weighted_memLp h (dress_memLp s hs'.le h hh) (le_of_lt hr))
  cases ch <;> simp only [channelApply,hMinusApply,hPlusApply,hdd,hn,g,channelPoissonSource] <;> ring

theorem original28_corrected (ch : HartreeChannel) (s R : ℝ) (hs : 3/2 < s) (hs' : s < 2)
    (hR : 2 ≤ R) (q ζ : Row) (hq : ContDiff ℝ ∞ q)
    (hq0 : q 0 = 0) (hqD : deriv q 0 = 0) (hfar : ∀ r > R, q r = r)
    (hζc : Continuous ζ) (hζs : HasCompactSupport ζ)
    (hζ : (∫ r, ζ r*channelResonance ch r ∂halfLineMeasure) ≠ 0)
    {ι : Type*} {χ : Row} (hχ : Cutoff χ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (S : Finset ι) (a : ι → ℝ) (l : ι → ℕ) (c : ι → ℝ),
      (∀ i ∈ S, a i < -1/2) → ∀ g : Row, InWeightedL2 s g →
      let b := rows S χ a l c P
      let F := fun x => g x + rows S χ a l c mon x
      let G := fun x => F x - channelApply ch b x
      let t := -channelPairing ch G / channelLimit ch
      let E := fun x => G x - t*channelApply ch q x
      InWeightedL2 s G ∧ InWeightedL2 s E ∧
      (∀ u : ℝ, channelPairing ch (fun x => G x - u*channelApply ch q x) = 0 ↔ u = t) ∧
      ∃ h : Row, ZeroSlopeDirichlet h ∧ InWeightedL2 (-s) h ∧
        WeakChannelEquation ch h E ∧
        (∫ r, ζ r*h r ∂halfLineMeasure) = 0 ∧
        channelApply ch (fun x => b x + t*q x + h x) =ᵐ[halfLineMeasure] F ∧
        ExactPhysicalTails s h (channelPoissonSource ch h E) ∧
        |t| + wNorm s E + wNorm (-s) h +
          wNorm s (channelPoissonSource ch h E) ≤ C*wNorm s G ∧
        ∀ k : Row, ZeroSlopeDirichlet k → InWeightedL2 (-s) k →
          WeakChannelEquation ch k E →
          (∫ r, ζ r*k r ∂halfLineMeasure) = 0 →
          h =ᵐ[halfLineMeasure] k := by
  obtain ⟨C,hC,hsolve⟩ := original20_quantitative_affine ch s R hs hs' hR q ζ
    hq hq0 hqD hfar hζc hζs hζ
  refine ⟨C,hC,?_⟩
  intro S a l c ha g hg b F G t E
  have hG : InWeightedL2 s G := residual hχ S a l c ha ch hs'.le hg
  obtain ⟨hell,hE,h,hz,hh,he,h0,ht,hB,hu⟩ := hsolve G hG
  have hb := finite_rows hχ S a l c ha
  exact ⟨hG,hE,hell,h,hz,hh,he,h0,assemble ch s R t hs hs' hR q b h F hq hfar
    hb.profile hb.weighted hz hh ht,ht,hB,hu⟩

#print axioms assemble
#print axioms original28_corrected
end HBL.V7.Item28
