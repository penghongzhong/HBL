import HBL.V7.PhaseCorrectionEndpoints
import Mathlib.Analysis.SpecialFunctions.Complex.Arctan
import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic

/-!
Smoothness at the physical radial origin of the actual phase correction.
Use the arctangent power series in r^2 to avoid inferring smoothness
from a finite number of Taylor estimates.
-/
noncomputable section
open Filter Topology
open scoped ENNReal NNReal ContDiff
namespace HBL.V7.Phase

def atanCoeff (n : ℕ) : ℝ := (-1)^n/(2*(n:ℝ)+1)

theorem atanCoeff_norm (n : ℕ) : ‖atanCoeff n‖ ≤ 1 := by
  rw [atanCoeff,norm_div,norm_pow,norm_neg,norm_one,one_pow,
    Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  exact (div_le_iff₀ (by positivity : 0 < 2*(n:ℝ)+1)).2 (by simp)

def atanSeries (s : ℝ) : ℝ :=
  (FormalMultilinearSeries.ofScalars ℝ atanCoeff).sum s

theorem atanSeries_analytic_zero : AnalyticAt ℝ atanSeries 0 := by
  let p := FormalMultilinearSeries.ofScalars ℝ atanCoeff
  have hrad : (1 : ℝ≥0∞) ≤ p.radius := by
    have h := p.le_radius_of_bound (r := (1 : NNReal)) 1 (fun n => by
      have hn : ‖p n‖ ≤ 1 := by
        change ‖(FormalMultilinearSeries.ofScalars ℝ atanCoeff) n‖ ≤ 1
        rw [FormalMultilinearSeries.ofScalars_norm]
        exact atanCoeff_norm n
      simpa using hn)
    simpa using h
  exact (p.hasFPowerSeriesOnBall (zero_lt_one.trans_le hrad)).analyticAt

theorem atanSeries_tsum (s : ℝ) :
    atanSeries s = ∑' n : ℕ, atanCoeff n*s^n := by
  unfold atanSeries
  exact tsum_congr fun n => by
    rw [FormalMultilinearSeries.ofScalars_apply_eq,smul_eq_mul]

theorem arctan_eq_mul_ratio (r : ℝ) : Real.arctan r = r*atanRatio r := by
  by_cases hr : r = 0
  · simp [hr]
  · rw [atanRatio_ne_zero hr]
    field_simp [hr]

theorem atanRatio_eq_series {r : ℝ} (hr : ‖r‖ < 1) :
    atanRatio r = atanSeries (r^2) := by
  rw [atanSeries_tsum]
  by_cases h0 : r = 0
  · subst r
    rw [atanRatio_zero]
    have hsum : HasSum (fun n : ℕ => atanCoeff n*(0^2 : ℝ)^n) 1 := by
      convert (hasSum_single (f := fun n : ℕ => atanCoeff n*(0^2 : ℝ)^n) 0 (fun n hn => by
        simp [hn])) using 1
      norm_num [atanCoeff]
    exact hsum.tsum_eq.symm
  · have h := (Real.hasSum_arctan hr).mul_right r⁻¹
    have he (n : ℕ) :
        ((-1 : ℝ)^n*r^(2*n+1)/↑(2*n+1))*r⁻¹ =
          atanCoeff n*(r^2)^n := by
      unfold atanCoeff
      push_cast
      rw [pow_succ, pow_mul]
      field_simp [h0]
    simp_rw [he] at h
    rw [atanRatio_ne_zero h0,div_eq_mul_inv]
    exact h.tsum_eq.symm

def seriesProfile (β s : ℝ) : ℝ :=
  β*(Real.sqrt (1+s))⁻¹*(s/4-s*atanSeries s+
    Real.log (1+s)+atanSeries s-1)

theorem seriesProfile_smooth_zero (β : ℝ) :
    ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (seriesProfile β) 0 := by
  have ha : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) atanSeries 0 := atanSeries_analytic_zero.contDiffAt
  have h1 : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun s : ℝ => 1+s) 0 :=
    contDiffAt_const.add contDiffAt_id
  have hl : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun s : ℝ => Real.log (1+s)) 0 :=
    (Real.contDiffAt_log.mpr (by norm_num : (1+(0:ℝ)) ≠ 0)).comp 0 h1
  have hs : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun s : ℝ => Real.sqrt (1+s)) 0 :=
    h1.sqrt (by norm_num)
  have hi : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun s : ℝ => (Real.sqrt (1+s))⁻¹) 0 :=
    hs.inv (by norm_num)
  unfold seriesProfile
  fun_prop

theorem Bregular_eq_seriesProfile {β r : ℝ} (hr : ‖r‖ < 1) :
    Bregular β r = seriesProfile β (r^2) := by
  have h := arctan_eq_mul_ratio r
  unfold Bregular Qregular seriesProfile root
  rw [h,atanRatio_eq_series hr]
  ring

theorem Bregular_smooth (β : ℝ) : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (Bregular β) := by
  apply contDiff_iff_contDiffAt.mpr
  intro r
  by_cases hr : r = 0
  · subst r
    have h : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun r : ℝ => seriesProfile β (r^2)) 0 := by
      have hp : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun r : ℝ => r^2) 0 :=
        contDiffAt_id.pow 2
      have hs := seriesProfile_smooth_zero β
      have hp0 : (0:ℝ)^2 = 0 := by norm_num
      have hs' : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (seriesProfile β) ((fun r : ℝ => r^2) 0) := by
        change ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (seriesProfile β) ((0 : ℝ)^2)
        rw [hp0]
        exact hs
      exact ContDiffAt.fun_comp (f := fun r : ℝ => r^2) (g := seriesProfile β) 0 hs' hp
    apply h.congr_of_eventuallyEq
    filter_upwards [Metric.ball_mem_nhds (0:ℝ) one_pos] with x hx
    have hnorm : ‖x‖ < 1 := by simpa only [Metric.mem_ball,dist_zero_right] using hx
    exact Bregular_eq_seriesProfile hnorm
  · have ha : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) Real.arctan r := Real.contDiff_arctan.contDiffAt
    have hq : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) Q r := by
      have hp : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun x : ℝ => 1+x^2) r :=
        contDiffAt_const.add (contDiffAt_id.pow 2)
      have hl : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun x : ℝ => Real.log (1+x^2)) r :=
        ContDiffAt.fun_comp (f := fun x : ℝ => 1+x^2) (g := Real.log) r
          (Real.contDiffAt_log.mpr (by positivity)) hp
      have hdiv : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun x : ℝ => Real.arctan x/x) r :=
        ha.div contDiffAt_id hr
      unfold Q
      fun_prop
    have hW : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun x : ℝ => (root x)⁻¹) r := by
      have hp : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun x : ℝ => 1+x^2) r :=
        contDiffAt_const.add (contDiffAt_id.pow 2)
      have hs := hp.sqrt (by positivity : (1+r^2:ℝ) ≠ 0)
      exact hs.inv (by positivity)
    have h : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun x : ℝ => β*(root x)⁻¹*Q x) r :=
      (contDiffAt_const.mul hW).mul hq
    apply h.congr_of_eventuallyEq
    filter_upwards [isOpen_ne.mem_nhds hr] with x hx
    rw [Bregular,Qregular_eq hx]

/-- Smoothness of the actual radial lift in any real Hilbert space,
in particular the three-dimensional Euclidean space. -/
theorem radial_Bregular_smooth {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (β : ℝ) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun x : E => Bregular β ‖x‖) := by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  by_cases hx : x = 0
  · subst x
    have hs : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun x : E => ‖x‖^2) 0 :=
      (contDiff_norm_sq ℝ).contDiffAt
    have h : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun x : E => seriesProfile β (‖x‖^2)) 0 := by
      have hp := seriesProfile_smooth_zero β
      have hp0 : ‖(0:E)‖^2=0 := by simp
      have hp' : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (seriesProfile β) ((fun x : E => ‖x‖^2) 0) := by
        change ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (seriesProfile β) (‖(0:E)‖^2)
        rw [hp0]
        exact hp
      exact ContDiffAt.fun_comp (f := fun x : E => ‖x‖^2) (g := seriesProfile β) 0 hp' hs
    apply h.congr_of_eventuallyEq
    filter_upwards [Metric.ball_mem_nhds (0:E) one_pos] with y hy
    have hn : ‖y‖ < 1 := by simpa only [Metric.mem_ball,dist_zero_right] using hy
    apply Bregular_eq_seriesProfile
    simpa only [Real.norm_eq_abs,abs_of_nonneg (norm_nonneg y)] using hn
  · exact (Bregular_smooth β).contDiffAt.comp x (contDiffAt_norm ℝ hx)

#print axioms atanSeries_analytic_zero
#print axioms atanRatio_eq_series
#print axioms Bregular_smooth
#print axioms radial_Bregular_smooth
end HBL.V7.Phase
