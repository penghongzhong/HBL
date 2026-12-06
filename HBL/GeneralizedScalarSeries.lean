import HBL.GeneralizedMultipoleBounds
import HBL.V7.MultipoleSeries
import Mathlib.Analysis.Analytic.Binomial
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Tactic

noncomputable section
open scoped BigOperators ENNReal
namespace HBL.GeneralizedScalarSeries
open HBL.GeneralizedCutoffClassification HBL.GeneralizedCutoffRankAudit
open Polynomial

theorem choose_falling (a : ℝ) (n : ℕ) :
    Ring.choose a n =
      (∏ j ∈ Finset.range n, (a-(j:ℝ))) / (Nat.factorial n : ℝ) := by
  have hp (k : ℕ) : (descPochhammer ℤ k).smeval a =
      ∏ j ∈ Finset.range k, (a-(j:ℝ)) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [descPochhammer_succ_right,Polynomial.smeval_mul,ih,Finset.prod_range_succ]
      simp [Polynomial.smeval_sub,Polynomial.smeval_X,Polynomial.smeval_natCast]
  rw [Ring.choose_eq_smul,hp,smul_eq_mul,div_eq_mul_inv,mul_comm]

theorem rpow_series (a z : ℝ) (hz : |z| < 1) :
    HasSum (fun n : ℕ => Ring.choose a n*z^n) ((1+z)^a) := by
  have hz' : z ∈ Metric.eball (0:ℝ) 1 := by
    rw [← ENNReal.ofReal_one, Metric.eball_ofReal]
    simpa [Metric.mem_ball,Real.dist_eq] using hz
  have h := (Real.one_add_rpow_hasFPowerSeriesOnBall_zero (a := a)).hasSum hz'
  simpa [binomialSeries_apply,smul_eq_mul,binomialSeries,
    FormalMultilinearSeries.coeff_ofScalars,mul_comm] using h

theorem neg_even_power (z : ℝ) (n : ℕ) : (-z)^(2*n) = z^(2*n) := by
  calc
    _ = ((-z)^2)^n := pow_mul _ _ _
    _ = (z^2)^n := by rw [show (-z)^2 = z^2 by ring]
    _ = _ := (pow_mul _ _ _).symm

theorem neg_odd_power (z : ℝ) (n : ℕ) : (-z)^(2*n+1) = -(z^(2*n+1)) := by
  rw [pow_succ,pow_succ,neg_even_power]
  ring

theorem odd_difference (a z : ℝ) (hz : |z| < 1) :
    HasSum (fun n : ℕ => 2*Ring.choose a (2*n+1)*z^(2*n+1))
      ((1+z)^a-(1-z)^a) := by
  let F : ℕ → ℝ := fun n => Ring.choose a n*z^n-Ring.choose a n*(-z)^n
  have hneg : |-z| < 1 := by simpa only [abs_neg] using hz
  have hF : HasSum F ((1+z)^a-(1-z)^a) := by
    simpa only [F, Pi.sub_apply, sub_eq_add_neg] using (rpow_series a z hz).sub (rpow_series a (-z) hneg)
  have h0 (n : ℕ) : F (2*n) = 0 := by
    unfold F
    rw [neg_even_power,sub_self]
  have h1 (n : ℕ) : F (2*n+1) = 2*Ring.choose a (2*n+1)*z^(2*n+1) := by
    unfold F
    rw [neg_odd_power]
    ring
  have hi : Function.Injective (fun n : ℕ => 2*n+1) := by
    intro x y h
    change 2*x+1 = 2*y+1 at h
    omega
  have ho : Summable (fun n : ℕ => F (2*n+1)) :=
    hF.summable.comp_injective hi
  have he : HasSum (fun n : ℕ => F (2*n)) 0 := by
    simp [h0]
  have hv : (∑' n : ℕ,F (2*n+1)) = (1+z)^a-(1-z)^a := by
    simpa only [zero_add] using (he.even_add_odd ho.hasSum).unique hF
  have hs : HasSum (fun n : ℕ => F (2*n+1)) ((1+z)^a-(1-z)^a) := by
    rw [← hv]
    exact ho.hasSum
  simpa only [h1] using hs

def normalized (alpha z : ℝ) : ℝ :=
  if z = 0 then 1 else
    if alpha = 1 then Real.log ((1+z)/(1-z))/(2*z)
    else ((1+z)^(alpha-1)-(1-z)^(alpha-1))/(2*(alpha-1)*z)

theorem normalized_general_series (alpha z : ℝ) (hz : |z| < 1) :
    HasSum (fun n : ℕ => GeneralizedCutoffClassification.coeff alpha n*z^(2*n)) (normalized alpha z) := by
  by_cases h0 : z = 0
  · subst z
    have he : (fun n : ℕ => GeneralizedCutoffClassification.coeff alpha n*(0:ℝ)^(2*n)) =
        fun n => if n = 0 then 1 else 0 := by
      funext n
      by_cases hn : n = 0
      · subst n
        simp [coeff_zero_order]
      · simp [hn,zero_pow (show 2*n ≠ 0 by omega)]
    rw [he]
    simpa [normalized] using (hasSum_ite_eq (0:ℕ) (1:ℝ))
  by_cases h1 : alpha = 1
  · subst alpha
    simpa [normalized,h0,GeneralizedCutoffClassification.coeff,HBL.V7.Multipole.coeff,one_div] using
      HBL.V7.Multipole.normalized_series z hz h0
  · have ha : alpha-1 ≠ 0 := sub_ne_zero.mpr h1
    have h := (odd_difference (alpha-1) z hz).mul_left (2*(alpha-1)*z)⁻¹
    have he (n : ℕ) :
        (2*(alpha-1)*z)⁻¹*(2*Ring.choose (alpha-1) (2*n+1)*z^(2*n+1)) =
        GeneralizedCutoffClassification.coeff alpha n*z^(2*n) := by
      rw [GeneralizedCutoffClassification.coeff,if_neg h1,nonlogCoeff,← choose_falling,pow_succ]
      field_simp [ha,h0]
    simp_rw [he] at h
    simpa [normalized,h0,h1,div_eq_mul_inv,mul_comm] using h

#print axioms choose_falling
#print axioms rpow_series
#print axioms neg_even_power
#print axioms neg_odd_power
#print axioms odd_difference
#print axioms normalized_general_series
end HBL.GeneralizedScalarSeries
