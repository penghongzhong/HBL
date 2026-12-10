module
public import HBL.V7.Original23Op
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Tactic.Measurability
@[expose] public section

/-! The cutoff increment absorbs the logarithm at *all* radii.
There is no need to split off the annular region in the global estimate. -/
noncomputable section
open MeasureTheory Set
namespace HBL.V7.Item24
open Item23
abbrev halfLineMeasure : Measure ℝ := volume.restrict (Ioi (0:ℝ))

theorem hartreeKernel_uncurry_measurable : Measurable (Function.uncurry hartreeKernel) := by
  unfold Function.uncurry hartreeKernel bubble
  measurability

lemma hartreeKernel_symm (r s : ℝ) : hartreeKernel r s = hartreeKernel s r := by
  unfold hartreeKernel
  rw [add_comm r s, abs_sub_comm r s]
  ring

lemma hartreeRadialLog_nonneg (r s : ℝ) (hr : 0 < r) (hs : 0 < s) :
    0 ≤ hartreeRadialLog r s := by
  by_cases h : r = s
  · simp [hartreeRadialLog,h]
  apply Real.log_nonneg
  rw [le_div_iff₀ (abs_pos.mpr (sub_ne_zero.mpr h)),one_mul]
  exact abs_le.mpr ⟨by linarith, by linarith⟩

lemma hartreeKernel_abs_eq (r s : ℝ) (hr : 0 < r) (hs : 0 < s) :
    |hartreeKernel r s| = |8 * Real.pi * hartreeKappa| *
      bubble r ^ 3 * bubble s ^ 3 * hartreeRadialLog r s := by
  have hlog := hartreeRadialLog_nonneg r s hr hs
  change |8 * Real.pi * hartreeKappa * bubble r ^ 3 * bubble s ^ 3 *
    hartreeRadialLog r s| = _
  rw [abs_mul,abs_mul,abs_mul,abs_of_nonneg hlog,
    abs_of_nonneg (show 0 ≤ bubble r ^ 3 by unfold bubble; positivity),
    abs_of_nonneg (show 0 ≤ bubble s ^ 3 by unfold bubble; positivity)]

lemma bubble_pow_three_le_inv_pow_three (r : ℝ) (hr : 0 < r) :
    bubble r ^ 3 ≤ r⁻¹ ^ 3 := by
  have hs : r ≤ Real.sqrt (1+r^2) :=
    by simpa only [Real.sqrt_sq hr.le] using Real.sqrt_le_sqrt (show r^2 ≤ 1+r^2 by linarith)
  exact pow_le_pow_left₀ (by positivity)
    ((inv_le_inv₀ (by positivity : 0 < Real.sqrt (1+r^2)) hr).mpr hs) 3

structure Mask (η : ℝ → ℝ) (R L : ℝ) : Prop where
  pos : 0 < R
  nn : 0 ≤ L
  meas : Measurable η
  flat : ∀ r s, 0 < s → s ≤ r → r ≤ R → η s = η r
  lip : ∀ r s, 0 < s → s ≤ r → |η s - η r| ≤ L * R⁻¹ * (r - s)

def kernel (η : ℝ → ℝ) (r s : ℝ) := hartreeKernel r s * (η s - η r)
def factor (L : ℝ) := |8 * Real.pi * hartreeKappa| * (2 * L)
def large (R : ℝ) := (Ioi R).indicator (fun x : ℝ => x⁻¹ ^ 6)
def small (x : ℝ) := (1 + x^2)⁻¹

theorem skew (η : ℝ → ℝ) (r s : ℝ) : kernel η s r = -kernel η r s := by
  rw [kernel, kernel, hartreeKernel_symm s r]
  ring

theorem absorb {r s : ℝ} (hs : 0 < s) (h : s ≤ r) :
    hartreeRadialLog r s * (r - s) ≤ 2 * s := by
  rcases h.eq_or_lt with h|h
  · rw [← h,sub_self,mul_zero]; positivity
  have hd := sub_pos.mpr h
  have hr := hs.trans h
  unfold hartreeRadialLog
  rw [abs_of_pos hd]
  refine (mul_le_mul_of_nonneg_right
    (Real.log_le_sub_one_of_pos (show 0 < (r+s) / (r-s) by positivity)) hd.le).trans ?_
  rw [sub_mul,div_mul_cancel₀ _ hd.ne']
  linarith

theorem small_le {s : ℝ} (_hs : 0 < s) :
    (s * bubble s ^ 3)^2 ≤ small s := by
  rw [mul_pow,← pow_mul]
  have hm : bubble s ^ (3*2) = (1+s^2)⁻¹ ^ 3 := by
    unfold bubble
    rw [inv_pow,inv_pow]
    congr 1
    rw [show (3*2 : ℕ) = 2*3 by decide,pow_mul,Real.sq_sqrt (by positivity)]
  rw [hm,small]
  have h : (1+s^2)⁻¹ ≤ 1 := (inv_le_one₀ (by positivity)).2 (by nlinarith)
  calc
    _ ≤ (1+s^2) * (1+s^2)⁻¹ ^ 3 := by exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = (1+s^2)⁻¹ ^ 2 := by field_simp
    _ ≤ (1+s^2)⁻¹ := by nlinarith [show 0 < (1+s^2)⁻¹ by positivity]

variable {η : ℝ → ℝ} {R L : ℝ}

theorem ordered (m : Mask η R L) {r s : ℝ} (hs : 0 < s) (h : s ≤ r) :
    kernel η r s ^ 2 ≤ (factor L * R⁻¹)^2 * (large R r * small s) := by
  have hr := hs.trans_le h
  by_cases hR : R < r
  · have hp := m.pos
    have hL := m.nn
    have hlog := hartreeRadialLog_nonneg r s hr hs
    have h₁ : hartreeRadialLog r s * |η s - η r| ≤ L * R⁻¹ * (2 * s) := by
      refine (mul_le_mul_of_nonneg_left (m.lip r s hs h) hlog).trans ?_
      rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left (absorb hs h) (by positivity)
    have hb : 0 ≤ bubble s := by unfold bubble; positivity
    have hb' : 0 ≤ bubble r := by unfold bubble; positivity
    have hpw : |kernel η r s| ≤ factor L * R⁻¹ * (r⁻¹ ^ 3 * (s * bubble s ^ 3)) := by
      rw [kernel, abs_mul, hartreeKernel_abs_eq r s hr hs, mul_assoc]
      refine (mul_le_mul_of_nonneg_left h₁ (by positivity)).trans ?_
      have h₂ := bubble_pow_three_le_inv_pow_three r hr
      unfold factor
      calc
        _ ≤ |8 * Real.pi * hartreeKappa| * r⁻¹ ^ 3 * bubble s ^ 3 * (L * R⁻¹ * (2*s)) := by
          gcongr
        _ = _ := by ring
    rw [← sq_abs,large,indicator_of_mem (show r ∈ Ioi R from hR)]
    refine (pow_le_pow_left₀ (abs_nonneg _) hpw 2).trans ?_
    rw [mul_pow, mul_pow (r⁻¹ ^ 3), ← pow_mul]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (small_le hs)
      (by positivity)) (sq_nonneg _)
  · rw [kernel,m.flat r s hs h (le_of_not_gt hR),sub_self,mul_zero,large,
      indicator_of_notMem (show r ∉ Ioi R from hR)]
    simp

lemma large_nn (R x : ℝ) : 0 ≤ large R x :=
  indicator_nonneg (fun _ _ => by positivity) _

theorem majorant (m : Mask η R L) {r s : ℝ} (hr : 0 < r) (hs : 0 < s) :
    kernel η r s ^ 2 ≤ (factor L * R⁻¹)^2 *
      (large R r * small s + small r * large R s) := by
  rcases le_total s r with h|h
  · refine (ordered m hs h).trans (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_right (mul_nonneg ?_ (large_nn R s))) (sq_nonneg _))
    unfold small; positivity
  · rw [skew,neg_sq]
    refine (ordered m hr h).trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _))
    rw [mul_comm (large R s)]
    exact le_add_of_nonneg_left (mul_nonneg (large_nn R r) (by unfold small; positivity))

#print axioms skew
#print axioms absorb
#print axioms majorant


abbrev μ := halfLineMeasure
abbrev ν := μ.prod μ



def cost (L : ℝ) := factor L ^ 2 * (2/5) * (∫ x, small x ∂μ)

theorem tail (hR : 0 < R) :
    Integrable (large R) μ ∧ (∫ r, large R r ∂μ) = R⁻¹ ^ 5 / 5 := by
  have e : (fun x : ℝ => x⁻¹ ^ 6) = (fun x : ℝ => x ^ (-6:ℝ)) := by
    funext x
    norm_num [inv_pow]
  rw [large,e]
  constructor
  · rw [integrable_indicator_iff measurableSet_Ioi, IntegrableOn,μ,halfLineMeasure,
      Measure.restrict_restrict_of_subset (Ioi_subset_Ioi hR.le)]
    exact integrableOn_Ioi_rpow_of_lt (by norm_num) hR
  · rw [integral_indicator measurableSet_Ioi,μ,halfLineMeasure,
      Measure.restrict_restrict_of_subset (Ioi_subset_Ioi hR.le),
      integral_Ioi_rpow_of_lt (by norm_num : (-6:ℝ) < -1) hR]
    norm_num [inv_pow]

theorem scale (m : Mask η 1 L) (hR : 0 < R) : Mask (fun x => η (x/R)) R L := by
  refine ⟨hR,m.nn,m.meas.comp (measurable_id.div_const R),?_,?_⟩
  · intro r s hs h hle
    exact m.flat _ _ (div_pos hs hR) (div_le_div_of_nonneg_right h hR.le)
      ((div_le_one hR).mpr hle)
  · intro r s hs h
    refine (m.lip _ _ (div_pos hs hR) (div_le_div_of_nonneg_right h hR.le)).trans_eq ?_
    simp only [inv_one,mul_one,div_eq_mul_inv]
    ring

theorem global_square (m : Mask η R L) :
    MemLp (Function.uncurry (kernel η)) 2 ν ∧
      (∫ p : ℝ × ℝ, kernel η p.1 p.2 ^ 2 ∂ν) ≤ Item24.cost L * R⁻¹ ^ 7 := by
  obtain ⟨ha,ht⟩ := tail m.pos
  have hb : Integrable small μ := integrable_inv_one_add_sq.integrableOn
  have hu := ha.mul_prod hb
  have hv := hb.mul_prod ha
  have hmeas : AEStronglyMeasurable (Function.uncurry (kernel η)) ν :=
    (hartreeKernel_uncurry_measurable.mul
      ((m.meas.comp measurable_snd).sub (m.meas.comp measurable_fst))).aestronglyMeasurable
  have hg := (hu.add hv).const_mul ((factor L * R⁻¹)^2)
  have hp : ∀ᵐ p ∂ν, 0 < p.1 ∧ 0 < p.2 := by
    rw [ν,μ,halfLineMeasure,Measure.prod_restrict]
    exact ae_restrict_mem (measurableSet_Ioi.prod measurableSet_Ioi)
  have hi : Integrable (fun p : ℝ × ℝ => kernel η p.1 p.2 ^ 2) ν := by
    refine hg.mono' (hmeas.pow 2) ?_
    filter_upwards [hp] with p h
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    exact majorant m h.1 h.2
  refine ⟨(memLp_two_iff_integrable_sq hmeas).mpr hi,?_⟩
  refine (integral_mono_ae hi hg ?_).trans_eq ?_
  · filter_upwards [hp] with p h
    exact majorant m h.1 h.2
  · simp only [Pi.add_apply, ν]
    rw [integral_const_mul, integral_add hu hv, integral_prod_mul (large R) small,
      integral_prod_mul small (large R), ht]
    unfold cost
    ring

#print axioms tail
#print axioms scale
#print axioms global_square

variable {χ : ℝ → ℝ} {B : ℝ}

def core (η χ : ℝ → ℝ) (x y : ℝ) :=
  χ x * base x y * (η y - η x) * χ y

def rowK (η χ : ℝ → ℝ) (w : W) (p : I × I) :=
  core η χ p.1 p.2 * w p

theorem scaled (η χ : ℝ → ℝ) (hR : 0 < R) (x y : I) :
    R^6 * (χ x * kernel (fun r => η (r/R)) (R*x) (R*y) * χ y) =
      rowK η χ (src R) (x,y) := by
  have hx := xpos x.property
  have hy := xpos y.property
  change R^6 * (χ x * (hartreeKernel (R*x) (R*y) * (η (R*y/R) - η (R*x/R))) * χ y) =
    (χ x * base x y * (η y - η x) * χ y) * G (arg x) (arg y) (sizeParam R)
  rw [mul_div_cancel_left₀ _ hR.ne',mul_div_cancel_left₀ _ hR.ne']
  calc
    _ = χ x * (R^6 * hartreeKernel (R*x) (R*y)) * (η y - η x) * χ y := by ring
    _ = _ := by rw [scaled_kernel hR hx hy]; ring

theorem core_bound_ordered (m : Mask η 1 L) (hc : ∀ x : I, |χ x| ≤ B)
    (x y : I) (h : y.val ≤ x.val) :
    |core η χ x y| ≤ B * (|8 * Real.pi * hartreeKappa| * 4^3 * 4^3) * (L*8) * B := by
  have hx := xpos x.property
  have hy := xpos y.property
  have hL := m.nn
  have hl := hartreeRadialLog_nonneg x y hx hy
  have ht : hartreeRadialLog x y * |η y - η x| ≤ L * 8 := by
    have hdiff := m.lip x y hy h
    rw [inv_one,mul_one] at hdiff
    refine (mul_le_mul_of_nonneg_left hdiff hl).trans ?_
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left ((absorb hy h).trans (by linarith [y.property.2])) hL
  have hc0 := (abs_nonneg _).trans (hc x)
  have hi := xinv x.property
  have hj := xinv y.property
  rw [core, abs_mul,abs_mul,abs_mul,base,abs_mul,abs_mul,abs_mul,abs_pow,abs_pow,
    abs_of_pos (inv_pos.mpr hx),abs_of_pos (inv_pos.mpr hy),
    abs_of_nonneg (show 0 ≤ hartreeRadialLog x y from hl)]
  rw [← mul_assoc |χ x| _ (hartreeRadialLog x y),mul_assoc _ (hartreeRadialLog x y) |η y - η x|]
  have hu : 0 ≤ hartreeRadialLog x y := hl
  refine mul_le_mul ?_ (hc y) (abs_nonneg _) (by positivity)
  refine mul_le_mul ?_ ht (by positivity) (by positivity)
  refine mul_le_mul (hc x) ?_ (by positivity) hc0
  exact mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hi 3) (abs_nonneg _))
    (pow_le_pow_left₀ (by positivity) hj 3) (by positivity) (by positivity)

theorem core_bound (m : Mask η 1 L) (hc : ∀ x : I, |χ x| ≤ B) (x y : I) :
    |core η χ x y| ≤ B * (|8 * Real.pi * hartreeKappa| * 4^3 * 4^3) * (L*8) * B := by
  rcases le_total y.val x.val with h|h
  · exact core_bound_ordered m hc x y h
  have he : core η χ x y = -core η χ y x := by
    unfold core base hartreeRadialLog
    rw [add_comm x.val y.val,abs_sub_comm x.val y.val]
    ring
  rw [he,abs_neg]
  exact core_bound_ordered m hc y x h

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
def ann (B L : ℝ) := B * (|8 * Real.pi * hartreeKappa| * 4^3 * 4^3) * (L*8) * B

theorem annular (m : Mask η 1 L) (hc : ∀ x : I, |χ x| ≤ B)
    (T : W →ₗ[ℝ] E) (D : ℝ)
    (test : ∀ w : W, ∀ c : ℝ, (∀ p, |rowK η χ w p| ≤ c) → ‖T w‖ ≤ D*c)
    (n : ℕ) (R : ℝ) :
    ‖T (src R) - ∑ i ∈ Finset.range (n+1), sizeParam R ^ i • T (row i)‖ ≤
      D * (ann B L * rate n R) := by
  simp_rw [← map_smul T,← map_sum,← map_sub]
  apply test
  intro p
  rw [rowK,abs_mul]
  have ht := (ContinuousMap.norm_le _ (rate_nn n R)).mp (uniform n R) p
  rw [Real.norm_eq_abs] at ht
  exact mul_le_mul (core_bound m hc p.1 p.2) ht (abs_nonneg _)
    ((abs_nonneg _).trans (core_bound m hc p.1 p.2))

#print axioms scaled
#print axioms core_bound
#print axioms annular

theorem deep (u v : ℝ → ℝ) (hl : ∀ s, s ≤ R → η s = 1)
    (hr : ∀ r, 2*R ≤ r → η r = 0)
    (hu : ∀ r, r < 2*R → u r = 0) (hv : ∀ s, R < s → v s = 0)
    (r s : ℝ) :
    u r * kernel η r s * v s = u r * hartreeKernel r s * v s ∧
    v s * kernel η s r * u r = -(u r * hartreeKernel r s * v s) := by
  by_cases ha : r < 2*R
  · simp [hu r ha]
  by_cases hb : R < s
  · simp [hv s hb]
  rw [skew η r s,kernel,hl _ (le_of_not_gt hb),hr _ (le_of_not_gt ha)]
  constructor <;> ring

theorem original24_corrected (m : Mask η 1 L) (hR : 0 < R) :
    let k := kernel (fun x => η (x/R))
    (∀ r s, k s r = -k r s) ∧ MemLp (Function.uncurry k) 2 ν ∧
      (∫ p : ℝ × ℝ, k p.1 p.2 ^ 2 ∂ν) ≤ Item24.cost L * R⁻¹ ^ 7 :=
  ⟨fun r s => skew _ r s,global_square (scale m hR)⟩

#print axioms deep
#print axioms original24_corrected
end HBL.V7.Item24

