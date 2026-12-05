import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic

/-!
Actual product-Lebesgue cone volume for the positive spherical cap.
This isolates the geometric measure step of the angular coordinate law.
No spherical measure density is imposed as a definition.
-/
noncomputable section
open Set MeasureTheory Metric
open scoped ENNReal
namespace HBL.V7.Cone

abbrev E2 := EuclideanSpace ℝ (Fin 2)

def cone (s : ℝ) : Set (ℝ × E2) :=
  {p | p.1 ∈ Ioc 0 1 ∧ ‖p.2‖^2 < 1-p.1^2 ∧
    s^2 * ‖p.2‖^2 < (1-s^2)*p.1^2}

def q (s x : ℝ) : ℝ := (1-s^2)*x^2/s^2

theorem cone_measurable (s : ℝ) : MeasurableSet (cone s) := by
  unfold cone
  measurability

theorem slice_ball (s x : ℝ) (hs : 0 < s) (hs1 : s < 1)
    (hx : x ∈ Ioc (0 : ℝ) 1) :
    (Prod.mk x ⁻¹' cone s) =
      ball (0 : E2) (Real.sqrt (min (1-x^2) (q s x))) := by
  have hx0 : 0 ≤ x := hx.1.le
  have hx1 : x ≤ 1 := hx.2
  have hA : 0 ≤ 1-x^2 := by nlinarith
  have hB : 0 ≤ q s x := by
    unfold q
    exact div_nonneg (mul_nonneg (by nlinarith) (sq_nonneg x)) (sq_nonneg s)
  have hmin : 0 ≤ min (1-x^2) (q s x) := le_min hA hB
  ext y
  change (x ∈ Ioc (0 : ℝ) 1 ∧ ‖y‖^2 < 1-x^2 ∧
    s^2*‖y‖^2 < (1-s^2)*x^2) ↔
      y ∈ ball (0 : E2) (Real.sqrt (min (1-x^2) (q s x)))
  rw [mem_ball,dist_zero_right]
  have hs2 : 0 < s^2 := by positivity
  have he : s^2*‖y‖^2 < (1-s^2)*x^2 ↔ ‖y‖^2 < q s x := by
    rw [q,lt_div_iff₀ hs2,mul_comm (‖y‖^2) (s^2)]
  rw [he]
  constructor
  · rintro ⟨_,h1,h2⟩
    have h := lt_min h1 h2
    by_contra! hn
    nlinarith [Real.sq_sqrt hmin,Real.sqrt_nonneg (min (1-x^2) (q s x)),
      norm_nonneg y]
  · intro h
    have hy : ‖y‖^2 < min (1-x^2) (q s x) := by
      have hsq := pow_lt_pow_left₀ h (norm_nonneg y) (by decide : (2:ℕ) ≠ 0)
      simpa only [Real.sq_sqrt hmin] using hsq
    exact ⟨hx,hy.trans_le (min_le_left _ _),hy.trans_le (min_le_right _ _)⟩

theorem slice_empty (s x : ℝ) (hx : x ∉ Ioc (0 : ℝ) 1) :
    (Prod.mk x ⁻¹' cone s) = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro y hy
  exact hx hy.1

theorem slice_volume (s x : ℝ) (hs : 0 < s) (hs1 : s < 1)
    (hx : x ∈ Ioc (0 : ℝ) 1) :
    (volume : Measure E2) (Prod.mk x ⁻¹' cone s) =
      ENNReal.ofReal (Real.pi * min (1-x^2) (q s x)) := by
  have hA : 0 ≤ 1-x^2 := by nlinarith [hx.1,hx.2]
  have hB : 0 ≤ q s x := by
    unfold q
    exact div_nonneg (mul_nonneg (by nlinarith) (sq_nonneg x)) (sq_nonneg s)
  have hmin : 0 ≤ min (1-x^2) (q s x) := le_min hA hB
  rw [slice_ball s x hs hs1 hx,EuclideanSpace.volume_ball_fin_two,
    ← ENNReal.ofReal_pow (Real.sqrt_nonneg _),Real.sq_sqrt hmin,
    ← ENNReal.ofReal_mul hmin,mul_comm]

theorem q_le_ball_iff (s x : ℝ) (hs : 0 < s) (hx : 0 ≤ x) :
    q s x ≤ 1-x^2 ↔ x ≤ s := by
  unfold q
  rw [div_le_iff₀ (by positivity : 0 < s^2)]
  constructor
  · intro h
    by_contra! hn
    nlinarith [sq_nonneg (x-s)]
  · intro h
    nlinarith [sq_nonneg (x-s)]

def low (s : ℝ) : ℝ → ℝ :=
  (Ioc 0 s).indicator (fun x => Real.pi*q s x)

def high (s : ℝ) : ℝ → ℝ :=
  (Ioc s 1).indicator (fun x => Real.pi*(1-x^2))

def sectionArea (s x : ℝ) : ℝ := low s x+high s x

theorem sectionArea_nonneg (s x : ℝ) (hs : 0 < s) (hs1 : s < 1) :
    0 ≤ sectionArea s x := by
  unfold sectionArea low high
  apply add_nonneg
  · by_cases h : x ∈ Ioc (0:ℝ) s
    · rw [indicator_of_mem h]
      unfold q
      exact mul_nonneg Real.pi_pos.le (div_nonneg
        (mul_nonneg (by nlinarith) (sq_nonneg x)) (sq_nonneg s))
    · rw [indicator_of_notMem h]
  · by_cases h : x ∈ Ioc s (1:ℝ)
    · rw [indicator_of_mem h]
      exact mul_nonneg Real.pi_pos.le (by nlinarith [h.1,h.2])
    · rw [indicator_of_notMem h]

theorem sectionArea_volume (s x : ℝ) (hs : 0 < s) (hs1 : s < 1) :
    (volume : Measure E2) (Prod.mk x ⁻¹' cone s) =
      ENNReal.ofReal (sectionArea s x) := by
  by_cases hx : x ∈ Ioc (0 : ℝ) 1
  · rw [slice_volume s x hs hs1 hx]
    by_cases h : x ≤ s
    · have hL : x ∈ Ioc (0:ℝ) s := ⟨hx.1,h⟩
      have hH : x ∉ Ioc s (1:ℝ) := fun h' => (not_lt_of_ge h) h'.1
      have hmin := (q_le_ball_iff s x hs hx.1.le).2 h
      rw [min_eq_right hmin,sectionArea,low,high,indicator_of_mem hL,
        indicator_of_notMem hH,add_zero]
    · have h' : s < x := lt_of_not_ge h
      have hL : x ∉ Ioc (0:ℝ) s := fun h' => h h'.2
      have hH : x ∈ Ioc s (1:ℝ) := ⟨h',hx.2⟩
      have hmin : 1-x^2 ≤ q s x := le_of_not_ge
        (fun hle => h ((q_le_ball_iff s x hs hx.1.le).1 hle))
      rw [min_eq_left hmin,sectionArea,low,high,indicator_of_notMem hL,
        indicator_of_mem hH,zero_add]
  · have hL : x ∉ Ioc (0:ℝ) s := fun h => hx ⟨h.1,h.2.trans hs1.le⟩
    have hH : x ∉ Ioc s (1:ℝ) := fun h => hx ⟨hs.trans h.1,h.2⟩
    rw [slice_empty s x hx,measure_empty,sectionArea,low,high,
      indicator_of_notMem hL,indicator_of_notMem hH,add_zero,ENNReal.ofReal_zero]

theorem low_intervalIntegrable (s : ℝ) :
    IntervalIntegrable (fun x => Real.pi*q s x) volume 0 s := by
  apply Continuous.intervalIntegrable
  unfold q
  fun_prop

theorem high_intervalIntegrable (s : ℝ) :
    IntervalIntegrable (fun x : ℝ => Real.pi*(1-x^2)) volume s 1 := by
  apply Continuous.intervalIntegrable
  fun_prop

theorem sectionArea_integrable (s : ℝ) (hs : 0 < s) (hs1 : s < 1) :
    Integrable (sectionArea s) := by
  have hl := (intervalIntegrable_iff_integrableOn_Ioc_of_le hs.le).1
    (low_intervalIntegrable s)
  have hh := (intervalIntegrable_iff_integrableOn_Ioc_of_le hs1.le).1
    (high_intervalIntegrable s)
  exact ((integrable_indicator_iff measurableSet_Ioc).2 hl).add
    ((integrable_indicator_iff measurableSet_Ioc).2 hh)

theorem sectionArea_integral (s : ℝ) (hs : 0 < s) (hs1 : s < 1) :
    (∫ x, sectionArea s x) = 2*Real.pi*(1-s)/3 := by
  have hl := (intervalIntegrable_iff_integrableOn_Ioc_of_le hs.le).1
    (low_intervalIntegrable s)
  have hh := (intervalIntegrable_iff_integrableOn_Ioc_of_le hs1.le).1
    (high_intervalIntegrable s)
  unfold sectionArea low high
  rw [integral_add ((integrable_indicator_iff measurableSet_Ioc).2 hl)
    ((integrable_indicator_iff measurableSet_Ioc).2 hh),
    integral_indicator measurableSet_Ioc,integral_indicator measurableSet_Ioc,
    ← intervalIntegral.integral_of_le hs.le,← intervalIntegral.integral_of_le hs1.le]
  have he : (fun x : ℝ => Real.pi*q s x) =
      fun x => (Real.pi*(1-s^2)/s^2)*x^2 := by
    funext x
    unfold q
    ring
  have hc : IntervalIntegrable (fun _ : ℝ => (1 : ℝ)) volume s 1 :=
    continuous_const.intervalIntegrable s 1
  have hp : IntervalIntegrable (fun x : ℝ => x^2) volume s 1 :=
    (show Continuous (fun x : ℝ => x^2) by fun_prop).intervalIntegrable s 1
  rw [he,intervalIntegral.integral_const_mul,integral_pow,
    intervalIntegral.integral_const_mul,intervalIntegral.integral_sub hc hp,
    intervalIntegral.integral_const,integral_pow]
  simp only [zero_pow (by decide : (2+1:ℕ) ≠ 0),sub_zero,one_pow,
    smul_eq_mul,mul_one]
  push_cast
  field_simp [hs.ne']
  ring

theorem positive_cone_volume (s : ℝ) (hs : 0 < s) (hs1 : s < 1) :
    ((volume : Measure ℝ).prod (volume : Measure E2)) (cone s) =
      ENNReal.ofReal (2*Real.pi*(1-s)/3) := by
  rw [Measure.prod_apply (cone_measurable s)]
  simp_rw [sectionArea_volume s _ hs hs1]
  rw [← ofReal_integral_eq_lintegral_ofReal (sectionArea_integrable s hs hs1)
    (Filter.Eventually.of_forall (sectionArea_nonneg s · hs hs1)),
    sectionArea_integral s hs hs1]

#print axioms slice_ball
#print axioms slice_volume
#print axioms sectionArea_integral
#print axioms positive_cone_volume
end HBL.V7.Cone
