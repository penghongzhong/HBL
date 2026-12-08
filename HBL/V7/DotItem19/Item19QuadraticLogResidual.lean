import HBL.V7.DotItem19.Item19AffineSourceSharp
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

noncomputable section
open Set MeasureTheory Filter
open scoped Topology ContDiff
namespace HBL.V7.Item19
open HBL.Modulation.AffineTail HBL.V7.Item16Reuse HBL.V7.Item17Reuse

def quadraticLogBare (om : ℝ) (r : ℝ) : ℝ := -om / 2 * r^2 - 5*om*Real.log r

def quadraticLogProfile (χ : ℝ → ℝ) (om : ℝ) (r : ℝ) : ℝ :=
  χ r * quadraticLogBare om r

theorem quadraticLogProfile_contDiff (χ : ℝ → ℝ) (hχ : ContDiff ℝ 2 χ)
    (hzero : ∀ r ≤ 1, χ r = 0) (om : ℝ) : ContDiff ℝ 2 (quadraticLogProfile χ om) := by
  apply contDiff_iff_contDiffAt.2
  intro x
  by_cases hx : x=0
  · subst x
    have he : (fun _ : ℝ => (0:ℝ)) =ᶠ[𝓝 0] quadraticLogProfile χ om := by
      filter_upwards [Iio_mem_nhds (show (0:ℝ)<1 by norm_num)] with y hy
      simp [quadraticLogProfile,hzero y hy.le]
    exact (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq he.symm
  · have hpoly : ContDiffAt ℝ 2 (fun y : ℝ => -om/2*y^2) x :=
      contDiffAt_const.mul (contDiffAt_id.pow 2)
    have hlog : ContDiffAt ℝ 2 (fun y : ℝ => 5*om*Real.log y) x :=
      contDiffAt_const.mul (Real.contDiffAt_log.2 hx)
    exact hχ.contDiffAt.mul (hpoly.sub hlog)

theorem log_over_radius_zero :
    Tendsto (fun r : ℝ => Real.log r / r) atTop (𝓝 0) := by
  simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero

theorem quadraticLogProfile_p2_envelope (χ : ℝ → ℝ)
    (hχ : ContDiff ℝ 2 χ) (hzero : ∀ r ≤ 1, χ r = 0)
    (hfar : ∀ r ≥ 2, χ r = 1) (om : ℝ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x > 0, |quadraticLogProfile χ om x| ≤ M*x*Real.sqrt (1+x^2) := by
  let b := quadraticLogProfile χ om
  have hB : Continuous b := (quadraticLogProfile_contDiff χ hχ hzero om).continuous
  obtain ⟨B,hB0,hBd⟩ := ((isCompact_Icc (a:= (1:ℝ)) (b:=2)).image hB).isBounded.exists_pos_norm_le
  let M := max B (|om|/2+5*|om|)
  have hM : 0 ≤ M := hB0.le.trans (le_max_left _ _)
  have henv (x : ℝ) (hx : 0 < x) : |b x| ≤ M*x*Real.sqrt (1+x^2) := by
    by_cases h1 : x ≤ 1
    · simp [b,quadraticLogProfile,hzero x h1]
      positivity
    have hx1 : 1 ≤ x := le_of_lt (lt_of_not_ge h1)
    have hs : x ≤ Real.sqrt (1+x^2) := by
      rw [Real.le_sqrt hx.le (by positivity)]
      linarith
    have hg : x^2 ≤ x*Real.sqrt (1+x^2) := by
      simpa only [pow_two] using mul_le_mul_of_nonneg_left hs hx.le
    have htrue : |b x| ≤ M*x^2 := by
      by_cases h2 : 2 ≤ x
      · have hl : 0 ≤ Real.log x := Real.log_nonneg hx1
        have hlog : Real.log x ≤ x^2 := by
          have hq := Real.log_le_sub_one_of_pos hx
          nlinarith [sq_nonneg (x-1)]
        have hf : b x = -om / 2 * x^2 - 5*om*Real.log x := by
          simp [b,quadraticLogProfile,quadraticLogBare,hfar x h2]
        rw [hf]
        calc
          _ ≤ |-om / 2 * x^2| + |5*om*Real.log x| := abs_sub _ _
          _ = |om| / 2 * x^2 + 5 * |om| * Real.log x := by
            have ha : |-om / 2 * x^2| = |om| / 2 * x^2 := by
              rw [abs_mul,abs_div,abs_neg,abs_of_nonneg (sq_nonneg x)]
              norm_num
            have hb : |5*om*Real.log x| = 5 * |om| * Real.log x := by
              rw [abs_mul,abs_mul,abs_of_nonneg hl]
              norm_num
            rw [ha,hb]
          _ ≤ (|om| / 2 + 5 * |om|) * x^2 := by
            nlinarith [mul_le_mul_of_nonneg_left hlog (abs_nonneg om)]
          _ ≤ M*x^2 := mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg x)
      · have hba := hBd (b x) ⟨x,⟨hx1,le_of_not_ge h2⟩,rfl⟩
        have hx2 : 1 ≤ x^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hx1) hx.le]
        calc
          |b x| ≤ B := hba
          _ ≤ M := le_max_left _ _
          _ ≤ M*x^2 := by simpa using mul_le_mul_of_nonneg_left hx2 hM
    exact htrue.trans (by simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hg hM)
  exact ⟨M,hM,henv⟩

theorem quadraticLogProfile_nonlocal_tail (χ : ℝ → ℝ)
    (hχ : ContDiff ℝ 2 χ) (hzero : ∀ r ≤ 1, χ r = 0)
    (hfar : ∀ r ≥ 2, χ r = 1) (om : ℝ) :
    Tendsto (fun r => r^3*nonlocalApply (quadraticLogProfile χ om) r) atTop
      (𝓝 (-2*hartreeKappa*om*Real.pi^3)) := by
  let b := quadraticLogProfile χ om
  have hB := (quadraticLogProfile_contDiff χ hχ hzero om).continuous
  obtain ⟨M,hM,henv⟩ := quadraticLogProfile_p2_envelope χ hχ hzero hfar om
  have hlog2 : Tendsto (fun r : ℝ => Real.log r / r^2) atTop (𝓝 0) := by
    have ht := log_over_radius_zero.mul (tendsto_inv_atTop_zero : Tendsto Inv.inv atTop (𝓝 (0:ℝ)))
    convert ht using 1
    · funext r; simp [div_eq_mul_inv,pow_two,mul_assoc]
    · simp
  have hqb : Tendsto (fun r => b r / r^2) atTop (𝓝 (-om / 2)) := by
    have ht := (hlog2.const_mul (5*om)).const_sub (-om/2)
    apply (show Tendsto (fun r : ℝ => -om/2-5*om*(Real.log r/r^2)) atTop (𝓝 (-om/2)) by simpa using ht).congr'
    filter_upwards [eventually_gt_atTop (2:ℝ)] with r hr
    have hr0 : r ≠ 0 := by linarith
    simp only [b,quadraticLogProfile,quadraticLogBare,hfar r hr.le,one_mul]
    field_simp [hr0]
  convert original16_actual_operator_limit b hB.measurable.aemeasurable M (-om/2) hM henv hqb using 2
  ring

#print axioms quadraticLogProfile_contDiff
#print axioms quadraticLogProfile_nonlocal_tail
end HBL.V7.Item19
