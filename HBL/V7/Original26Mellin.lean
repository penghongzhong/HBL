module
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import Mathlib.Analysis.Complex.Convex

/-! Absolute convergence and differentiation of all log moments
from the zeroth real integral on the open strip. -/
@[expose] public section
noncomputable section
open Complex MeasureTheory Filter Set Topology
namespace HBL.V7.Item26

abbrev X := EuclideanSpace ℝ (Fin 3)

def strip : Set ℂ := {z | 1 < z.re ∧ z.re < 3}

def K (x y : X) : ℂ := ((‖x-y‖⁻¹)^2 : ℝ)
def L (y : X) : ℝ := Real.log ‖y‖
def row (x : X) (n : ℕ) (s : ℂ) (y : X) : ℂ :=
  K x y * exp (-(L y : ℂ)*s) * (L y : ℂ)^n
def F (x : X) (n : ℕ) (s : ℂ) := ∫ y, row x n s y

def Converges (x : X) : Prop := ∀ t : ℝ, 1 < t → t < 3 → Integrable (row x 0 t)

theorem strip_open : IsOpen strip :=
  (isOpen_lt continuous_const continuous_re).inter (isOpen_lt continuous_re continuous_const)

theorem row_meas (x : X) (n : ℕ) (s : ℂ) : Measurable (row x n s) := by
  unfold row K L
  fun_prop

theorem row_norm (x : X) (n : ℕ) (s : ℂ) (y : X) :
    ‖row x n s y‖ = ‖K x y‖ * Real.exp (-(L y)*s.re) * |L y|^n := by
  simp [row,Complex.norm_exp,Complex.mul_re]

theorem subexp (n : ℕ) {δ : ℝ} (hd : 0 < δ) (v : ℝ) :
    |v|^n ≤ ((n.factorial : ℝ)/δ^n) * Real.exp (δ*|v|) := by
  have h := Real.pow_div_factorial_le_exp _ (mul_nonneg hd.le (abs_nonneg v)) n
  rw [mul_pow,div_le_iff₀ (by positivity)] at h
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  simpa [mul_comm] using h

theorem bound (x : X) (n : ℕ) {a δ : ℝ} (hd : 0 < δ)
    {z : ℂ} (hl : a-δ < z.re) (hu : z.re < a+δ) (y : X) :
    ‖row x n z y‖ ≤ ((n.factorial : ℝ)/δ^n) *
      (‖row x 0 ↑(a-2*δ) y‖ + ‖row x 0 ↑(a+2*δ) y‖) := by
  simp only [row_norm,ofReal_re,pow_zero,mul_one]
  refine (mul_le_mul_of_nonneg_left (subexp n hd (L y)) (by positivity : 0 ≤
    ‖K x y‖ * Real.exp (-L y*z.re))).trans ?_
  rw [← mul_add]
  have hp : Real.exp (-L y*z.re + δ*|L y|) ≤
      Real.exp (-L y*(a-2*δ)) + Real.exp (-L y*(a+2*δ)) := by
    rcases le_total 0 (L y) with h|h
    · rw [abs_of_nonneg h]
      apply le_add_of_le_of_nonneg _ (Real.exp_pos _).le
      exact Real.exp_le_exp.mpr (by nlinarith)
    · rw [abs_of_nonpos h]
      apply le_add_of_nonneg_of_le (Real.exp_pos _).le
      exact Real.exp_le_exp.mpr (by nlinarith)
  rw [Real.exp_add] at hp
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hp (norm_nonneg _)) (by positivity))
  ring

variable {x : X} {s : ℂ}

theorem majorant (h : Converges x) (hs : s ∈ strip) (n : ℕ) :
    ∃ U ∈ 𝓝 s, ∃ g : X → ℝ, Integrable g ∧ ∀ y, ∀ z ∈ U, ‖row x n z y‖ ≤ g y := by
  obtain ⟨ha,hb⟩ := hs
  let δ := min (s.re-1) (3-s.re) / 4
  have hd : 0 < δ := div_pos (lt_min (by linarith) (by linarith)) (by norm_num)
  have h1 : 1 < s.re - 2 * δ := by unfold δ; linarith [min_le_left (s.re-1) (3-s.re)]
  have h2 : s.re + 2 * δ < 3 := by unfold δ; linarith [min_le_right (s.re-1) (3-s.re)]
  have hU : IsOpen {z : ℂ | s.re-δ < z.re ∧ z.re < s.re+δ} :=
    (isOpen_lt continuous_const continuous_re).inter (isOpen_lt continuous_re continuous_const)
  have hV : s ∈ {z : ℂ | s.re-δ < z.re ∧ z.re < s.re+δ} :=
    ⟨sub_lt_self _ hd, lt_add_of_pos_right _ hd⟩
  refine ⟨{z : ℂ | s.re-δ < z.re ∧ z.re < s.re+δ}, hU.mem_nhds hV,
    _, ((h _ h1 (by linarith)).norm.add (h _ (by linarith) h2).norm).const_mul
        ((n.factorial : ℝ)/δ^n), fun y z hz => bound x n hd hz.1 hz.2 y⟩

theorem log_integrable (h : Converges x) (hs : s ∈ strip) (n : ℕ) : Integrable (row x n s) := by
  obtain ⟨U,hU,g,hg,b⟩ := majorant h hs n
  exact hg.mono' (row_meas x n s).aestronglyMeasurable
    (Eventually.of_forall fun y => b y s (mem_of_mem_nhds hU))

theorem step (h : Converges x) (hs : s ∈ strip) (n : ℕ) :
    HasDerivAt (F x n) (-F x (n+1) s) s := by
  obtain ⟨U,hU,g,hg,b⟩ := majorant h hs (n+1)
  have hd (y : X) (z : ℂ) :
      HasDerivAt (fun v => row x n v y) (-row x (n+1) z y) z := by
    have hi := ((((hasDerivAt_id' z).const_mul (-(L y : ℂ))).cexp).const_mul
      (K x y)).mul_const ((L y : ℂ)^n)
    convert hi using 1
    · rfl
    unfold row
    rw [pow_succ]
    ring
  have hm := hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := row x n)
    (F' := fun z y => -row x (n+1) z y) hU
    (Eventually.of_forall fun z => (row_meas x n z).aestronglyMeasurable)
    (log_integrable h hs n) (row_meas x (n+1) s).aestronglyMeasurable.neg
    (Eventually.of_forall fun y z hz => by rw [norm_neg]; exact b y z hz) hg
    (Eventually.of_forall fun y z _ => hd y z)
  simpa only [F,integral_neg] using! hm.2

#print axioms majorant
#print axioms log_integrable
#print axioms step

/-! Continuation to the full complex strip from a real power identity. -/

def symbol (s : ℂ) : ℂ :=
  (Real.pi : ℂ)^2 * (Gamma ((3-s)/2) * Gamma ((s-1)/2) /
    (Gamma (s/2) * Gamma ((4-s)/2)))
def radial (x : X) (s : ℂ) := exp (-(L x : ℂ)*(s-1))
def value (x : X) (s : ℂ) := symbol s * radial x s


theorem positive_args (hs : s ∈ strip) :
    0 < ((3-s)/2).re ∧ 0 < ((s-1)/2).re ∧ 0 < (s/2).re ∧ 0 < ((4-s)/2).re := by
  obtain ⟨ha,hb⟩ := hs
  simp only [div_ofNat_re, sub_re, re_ofNat, one_re]
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

theorem symbol_ne_zero (hs : s ∈ strip) : symbol s ≠ 0 := by
  obtain ⟨h1,h2,h3,h4⟩ := positive_args hs
  exact mul_ne_zero (pow_ne_zero _ (ofReal_ne_zero.mpr Real.pi_pos.ne'))
    (div_ne_zero (mul_ne_zero (Gamma_ne_zero_of_re_pos h1) (Gamma_ne_zero_of_re_pos h2))
      (mul_ne_zero (Gamma_ne_zero_of_re_pos h3) (Gamma_ne_zero_of_re_pos h4)))

theorem symbol_diff (hs : s ∈ strip) : DifferentiableAt ℂ symbol s := by
  have gd (f : ℂ → ℂ) (hf : DifferentiableAt ℂ f s) (h : 0 < (f s).re) :
      DifferentiableAt ℂ (fun z => Gamma (f z)) s := by
    refine (differentiableAt_Gamma _ ?_).comp s hf
    intro m he
    rw [he, neg_re, natCast_re] at h
    linarith [Nat.cast_nonneg (α := ℝ) m]
  obtain ⟨h1,h2,h3,h4⟩ := positive_args hs
  have hu := (gd (fun z => (3-z)/2) (by fun_prop) h1).mul
    (gd (fun z => (z-1)/2) (by fun_prop) h2)
  have hv := (gd (fun z => z/2) (by fun_prop) h3).mul (gd (fun z => (4-z)/2) (by fun_prop) h4)
  exact (hu.div hv (mul_ne_zero (Gamma_ne_zero_of_re_pos h3)
      (Gamma_ne_zero_of_re_pos h4))).const_mul ((Real.pi : ℂ)^2)

theorem radial_deriv (x : X) (s : ℂ) :
    HasDerivAt (radial x) (-(L x : ℂ)*radial x s) s := by
  simpa only [radial,mul_one,one_mul,mul_comm (-(L x : ℂ)) (exp _)] using!
    (((hasDerivAt_id' s).sub_const 1).const_mul (-(L x : ℂ))).cexp

theorem analytic_symbol : AnalyticOnNhd ℂ symbol strip :=
  DifferentiableOn.analyticOnNhd (fun _ hs => (symbol_diff hs).differentiableWithinAt) strip_open

def RealPowers (x : X) : Prop := ∀ t : ℝ, 1 < t → t < 3 → F x 0 t = value x t

theorem RealPowers.converges (h : RealPowers x) : Converges x := by
  intro t ha hb
  by_contra hbad
  have hv : value x ↑t ≠ 0 := mul_ne_zero (symbol_ne_zero (s := ↑t) ⟨ha,hb⟩) (exp_ne_zero _)
  exact hv ((h t ha hb).symm.trans (integral_undef hbad))

theorem RealPowers.transfer (h : RealPowers x) : EqOn (F x 0) (value x) strip := by
  have hf : AnalyticOnNhd ℂ (F x 0) strip := DifferentiableOn.analyticOnNhd
    (fun _ hs => (step h.converges hs 0).differentiableAt.differentiableWithinAt) strip_open
  have hg : AnalyticOnNhd ℂ (value x) strip := DifferentiableOn.analyticOnNhd
    (fun s hs => ((symbol_diff hs).mul (radial_deriv x s).differentiableAt).differentiableWithinAt)
    strip_open
  have hc : Convex ℝ strip := (convex_halfSpace_re_gt 1).inter (convex_halfSpace_re_lt 3)
  refine hf.eqOn_of_preconnected_of_mem_closure hg hc.isPreconnected
    (z₀ := ((2:ℝ):ℂ)) ⟨by norm_num,by norm_num⟩ ?_
  rw [Metric.mem_closure_iff]
  intro ε he
  let d := min ε 1 / 2
  have hd : 0 < d := by unfold d; positivity
  have hu : d < 1 := by unfold d; linarith [min_le_right ε 1]
  have hl : d < ε := by unfold d; linarith [min_le_left ε 1]
  refine ⟨((2+d:ℝ):ℂ),⟨h _ (by linarith) (by linarith), ?_⟩,?_⟩
  · exact fun h' => (show 2+d ≠ 2 by linarith) (ofReal_injective (mem_singleton_iff.mp h'))
  · rwa [Complex.isometry_ofReal.dist_eq,Real.dist_eq,show 2-(2+d) = -d by ring,abs_neg,abs_of_pos hd]

#print axioms symbol_ne_zero
#print axioms analytic_symbol
#print axioms RealPowers.converges
#print axioms RealPowers.transfer

/-! Evaluation of the powers from the normalized real Riesz semigroup. -/

def normal (t : ℂ) : ℂ := Gamma ((3-t)/2) /
  ((Real.pi : ℂ) * (Real.sqrt Real.pi : ℂ) * (2:ℂ)^t * Gamma (t/2))

def normalized (t : ℂ) (y : X) : ℂ := normal t * (‖y‖ : ℂ)^(t-3)

/-- This input only uses real orders 1 and t, with 0 < t < 2. -/
def RealSemigroup (x : X) : Prop := ∀ t : ℝ, 0 < t → t < 2 →
  (∫ y, normalized 1 (x-y) * normalized t y) = normalized (1+t) x

theorem normal_one : normal 1 = 1 / (2*(Real.pi:ℂ)^2) := by
  have hg : Gamma (1/2) = (Real.sqrt Real.pi : ℂ) := by
    rw [← Real.Gamma_one_half_eq, ← Gamma_ofReal]
    rw [ofReal_div, ofReal_one, ofReal_ofNat]
  unfold normal
  rw [show ((3:ℂ)-1)/2 = 1 by norm_num, Gamma_one, hg, cpow_one]
  have hs : (Real.sqrt Real.pi : ℂ)^2 = (Real.pi : ℂ) := by
    rw [← ofReal_pow, Real.sq_sqrt Real.pi_pos.le]
  congr 1
  calc
    _ = 2*(Real.pi:ℂ)*(Real.sqrt Real.pi : ℂ)^2 := by ring
    _ = _ := by rw [hs]; ring

theorem ratio (s : ℂ) (hs : s ∈ strip) :
    normal 1 * normal (3-s) ≠ 0 ∧
    normal 1 * normal (3-s) * symbol s = normal (4-s) := by
  obtain ⟨h1,h2,h3,h4⟩ := positive_args hs
  have hp := ofReal_ne_zero.mpr Real.pi_pos.ne'
  have hq := ofReal_ne_zero.mpr (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have ha := Gamma_ne_zero_of_re_pos h1
  have hb := Gamma_ne_zero_of_re_pos h3
  have hc := Gamma_ne_zero_of_re_pos h4
  have hd : (2:ℂ)^(3-s) ≠ 0 := cpow_ne_zero_iff.mpr (.inl (by norm_num))
  rw [normal_one]
  unfold normal symbol
  rw [show 3-(3-s) = s by ring, show 3-(4-s) = s-1 by ring,
    show (2:ℂ)^(4-s) = 2*2^(3-s) by
      rw [show 4-s = 1+(3-s) by ring,cpow_add _ _ (by norm_num : (2:ℂ) ≠ 0),cpow_one]]
  constructor
  · exact mul_ne_zero (one_div_ne_zero (by exact mul_ne_zero (by norm_num) (pow_ne_zero _ hp)))
      (div_ne_zero hb (mul_ne_zero (mul_ne_zero (mul_ne_zero hp hq) hd) ha))
  · field_simp

theorem power_log {y : X} (hy : y ≠ 0) (s : ℂ) :
    (‖y‖:ℂ)^(-s) = exp (-(L y:ℂ)*s) := by
  rw [cpow_def_of_ne_zero (ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hy)),
    ← ofReal_log (norm_nonneg y)]
  simp [L]

def logIntegral (x : X) (n : ℕ) (s : ℂ) :=
  ∫ y : X, K x y * (‖y‖:ℂ)^(-s) * (L y:ℂ)^n

theorem integral_eq (x : X) (n : ℕ) (s : ℂ) : logIntegral x n s = F x n s := by
  apply integral_congr_ae
  filter_upwards [Measure.ae_ne (volume : Measure X) 0] with y hy
  simp only [row,power_log hy]

theorem radial_eq {x : X} (hx : x ≠ 0) (s : ℂ) :
    radial x s = (‖x‖:ℂ)^(-(s-1)) := (power_log hx (s-1)).symm

theorem RealSemigroup.powers {x : X} (h : RealSemigroup x) (hx : x ≠ 0) : RealPowers x := by
  intro t ht ht'
  have he := h (3-t) (by linarith) (by linarith)
  push_cast at he
  obtain ⟨hn,hr⟩ := ratio (t:ℂ) ⟨ht,ht'⟩
  have hrow (y : X) :
      normalized 1 (x-y) * normalized (3-(t:ℂ)) y =
      (normal 1 * normal (3-(t:ℂ))) *
        (K x y * (‖y‖:ℂ)^(-(t:ℂ)) * (L y:ℂ)^0) := by
    unfold normalized K
    rw [show (1:ℂ)-3 = -2 by norm_num,cpow_neg,cpow_two,show 3-(t:ℂ)-3 = -(t:ℂ) by ring,
      pow_zero, ofReal_pow, ofReal_inv, inv_pow]
    ring
  simp_rw [hrow] at he
  rw [integral_const_mul,show 1+(3-(t:ℂ)) = 4-t by ring] at he
  apply mul_left_cancel₀ hn
  rw [← integral_eq,value,← mul_assoc,hr,radial_eq hx]
  unfold normalized at he
  rw [show 4-(t:ℂ)-3 = -((t:ℂ)-1) by ring] at he
  exact he

#print axioms normal_one
#print axioms ratio
#print axioms integral_eq
#print axioms RealSemigroup.powers

/-! Riesz--Mellin calculus on R³ for every logarithmic order on the entire complex strip. -/


theorem log_order (h : RealPowers x) (n : ℕ) (hs : s ∈ strip) :
    iteratedDeriv n (value x) s = (-1:ℂ)^n * F x n s := by
  induction n generalizing s with
  | zero => simpa only [iteratedDeriv_zero, pow_zero, one_mul] using (h.transfer hs).symm
  | succ n ih =>
    have hlocal : iteratedDeriv n (value x) =ᶠ[𝓝 s] fun z => (-1:ℂ)^n * F x n z := by
      filter_upwards [strip_open.mem_nhds hs] with z hz
      exact ih hz
    rw [iteratedDeriv_succ, hlocal.deriv_eq, ((step h.converges hs n).const_mul _).deriv, pow_succ]
    ring

theorem first_formula (hs : s ∈ strip) (x : X) :
    HasDerivAt (value x) (deriv symbol s * radial x s +
      symbol s * (-(L x:ℂ) * radial x s)) s :=
  (symbol_diff hs).hasDerivAt.mul (radial_deriv x s)

theorem second_formula (hs : s ∈ strip) (x : X) :
    HasDerivAt (deriv (value x))
      (radial x s * (symbol s * (L x:ℂ)^2 - 2*deriv symbol s * (L x:ℂ) +
        deriv (deriv symbol) s)) s := by
  have he : deriv (value x) =ᶠ[𝓝 s] fun t =>
      deriv symbol t * radial x t + symbol t * (-(L x:ℂ) * radial x t) := by
    filter_upwards [strip_open.mem_nhds hs] with t ht
    exact (first_formula ht x).deriv
  have dh := (analytic_symbol.deriv s hs).differentiableAt.hasDerivAt
  have dr := radial_deriv x s
  have dm := (symbol_diff hs).hasDerivAt
  apply HasDerivAt.congr_of_eventuallyEq _ he
  apply HasDerivAt.congr_deriv ((dh.mul dr).add (dm.mul (dr.const_mul (-(L x:ℂ)))))
  ring

theorem original26_corrected (hx : x ≠ 0) (h : RealSemigroup x) (hs : s ∈ strip) :
    (∀ n : ℕ, Integrable (fun y : X => K x y * (‖y‖:ℂ)^(-s) * (L y:ℂ)^n)) ∧
    logIntegral x 0 s = symbol s * (‖x‖:ℂ)^(-(s-1)) ∧
    (∀ n : ℕ, logIntegral x n s = (-1:ℂ)^n *
      iteratedDeriv n (fun z => symbol z * (‖x‖:ℂ)^(-(z-1))) s) ∧
    logIntegral x 1 s = (‖x‖:ℂ)^(-(s-1)) * (symbol s * (L x:ℂ) - deriv symbol s) ∧
    logIntegral x 2 s = (‖x‖:ℂ)^(-(s-1)) * (symbol s * (L x:ℂ)^2 -
      2*deriv symbol s * (L x:ℂ) + deriv (deriv symbol) s) := by
  have hp := h.powers hx
  have hj (n : ℕ) : logIntegral x n s = (-1:ℂ)^n * iteratedDeriv n (value x) s := by
    rw [integral_eq, log_order hp n hs, ← mul_assoc, ← mul_pow]
    simp
  have he : (fun z => symbol z * (‖x‖:ℂ)^(-(z-1))) = value x := by
    ext1 z
    rw [value, radial_eq hx]
  refine ⟨?_,?_,by rw [he]; exact hj,?_,?_⟩
  · intro n
    refine (log_integrable hp.converges hs n).congr ?_
    filter_upwards [Measure.ae_ne (volume : Measure X) 0] with y hy
    simp only [row,power_log hy]
  · rw [integral_eq, hp.transfer hs, value, radial_eq hx]
  · rw [hj 1, iteratedDeriv_one, (first_formula hs x).deriv, radial_eq hx]
    ring
  · rw [hj 2, iteratedDeriv_succ, iteratedDeriv_one, (second_formula hs x).deriv, radial_eq hx]
    ring

#print axioms log_order
#print axioms first_formula
#print axioms second_formula
#print axioms original26_corrected

theorem radial_order (x : X) (n : ℕ) (s : ℂ) :
    iteratedDeriv n (radial x) s = (-(L x:ℂ))^n * radial x s := by
  induction n generalizing s with
  | zero => simp
  | succ n ih =>
    rw [iteratedDeriv_succ, show iteratedDeriv n (radial x) = _ from funext ih,
      ((radial_deriv x s).const_mul ((-(L x:ℂ))^n)).deriv, pow_succ, mul_assoc]

/-- The finite log table passed to the grouped remote calculation. -/
theorem expansion (hx : x ≠ 0) (h : RealSemigroup x) (hs : s ∈ strip) (n : ℕ) :
    logIntegral x n s = (‖x‖:ℂ)^(-(s-1)) * ∑ i ∈ Finset.range (n+1),
      (n.choose i:ℂ) * (-1:ℂ)^(n-i) * iteratedDeriv (n-i) symbol s * (L x:ℂ)^i := by
  have he : logIntegral x n s = (-1:ℂ)^n * iteratedDeriv n (radial x * symbol) s := by
    rw [show radial x * symbol = value x by ext1 z; exact mul_comm _ _,
      integral_eq, log_order (h.powers hx) n hs, ← mul_assoc, ← mul_pow]
    simp
  have hr : ContDiffAt ℂ n (radial x) s :=
    ((Differentiable.analyticAt (f := radial x)
      (fun z => (radial_deriv x z).differentiableAt)) (z := s)).contDiffAt
  rw [he, iteratedDeriv_mul hr (analytic_symbol s hs).contDiffAt, Finset.mul_sum, Finset.mul_sum,
    ← radial_eq hx]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hc : (-1:ℂ)^n * (-(L x:ℂ))^i = (-1:ℂ)^(n-i) * (L x:ℂ)^i := by
    calc
      _ = (-1:ℂ)^(n-i+i) * (-(L x:ℂ))^i := by rw [Nat.sub_add_cancel hi']
      _ = _ := by rw [pow_add,mul_assoc,← mul_pow]; simp
  rw [radial_order]
  linear_combination (n.choose i:ℂ) * radial x s * iteratedDeriv (n-i) symbol s * hc

#print axioms expansion
end HBL.V7.Item26
