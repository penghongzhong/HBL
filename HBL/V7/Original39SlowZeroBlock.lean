import HBL.AffineTailLemmaClosed
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import HBL.ThresholdTestExistence
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
Original v7 environment 39: the exact physical resonance pairings,
elliptic square identity, and uniformly bounded fundamental matrix
for the scalar time-dependent monopole coefficient.
-/
noncomputable section
open MeasureTheory Set Filter
open scoped Topology ContDiff BigOperators
namespace HBL.V7.Original39
open HBL.Modulation HBL.Modulation.AffineTail

abbrev Mat := Matrix (Fin 2) (Fin 2) ℝ

def density (psi : ℝ → ℝ) (r : ℝ) : ℝ := bubble r ^ 2 * psi r ^ 2

def aMinus : ℝ := ∫ r in Ioi (0 : ℝ), density resonanceMinus r

def aPlus : ℝ := 3 * ∫ r in Ioi (0 : ℝ), density resonancePlus r

private theorem bubble_sq' (r : ℝ) : bubble r ^ 2 = (1 + r ^ 2)⁻¹ := by
  unfold bubble
  rw [inv_pow, Real.sq_sqrt (by positivity)]

private theorem density_int (psi : ℝ → ℝ) (hc : Continuous psi)
    (hb : ∀ r > 0, |psi r| ≤ 1) :
    IntegrableOn (density psi) (Ioi (0 : ℝ)) := by
  have hcont : Continuous (density psi) :=
    (bubble_contDiff_infty.continuous.pow 2).mul (hc.pow 2)
  refine integrable_inv_one_add_sq.integrableOn.mono' hcont.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
  have hsq : psi r ^ 2 ≤ 1 := by
    have hh := pow_le_pow_left₀ (abs_nonneg (psi r)) (hb r hr) 2
    simpa only [sq_abs, one_pow] using hh
  rw [Real.norm_of_nonneg (show 0 ≤ density psi r by unfold density; positivity)]
  unfold density
  rw [bubble_sq']
  simpa only [mul_one] using mul_le_mul_of_nonneg_left hsq
    (inv_nonneg.mpr (show 0 ≤ 1 + r ^ 2 by positivity))

private theorem density_pos (psi : ℝ → ℝ) (hc : Continuous psi)
    (hi : IntegrableOn (density psi) (Ioi (0 : ℝ)))
    (hne : psi (1/2) ≠ 0) : 0 < ∫ r in Ioi (0 : ℝ), density psi r := by
  have hcont : Continuous (density psi) :=
    (bubble_contDiff_infty.continuous.pow 2).mul (hc.pow 2)
  have hnon (r : ℝ) : 0 ≤ density psi r := by unfold density; positivity
  have hp : 0 < density psi (1/2) := by
    unfold density
    exact mul_pos (sq_pos_of_ne_zero (by unfold bubble; positivity))
      (sq_pos_of_ne_zero hne)
  have hloc : 0 < ∫ r in (0:ℝ)..1, density psi r :=
    intervalIntegral.integral_pos zero_lt_one hcont.continuousOn
      (fun r _ => hnon r) ⟨1/2, ⟨by norm_num, by norm_num⟩, hp⟩
  rw [intervalIntegral.integral_of_le zero_le_one] at hloc
  exact hloc.trans_le (setIntegral_mono_set hi
    (Filter.Eventually.of_forall hnon)
    (Filter.Eventually.of_forall fun _ ht => ht.1))

private theorem minus_int : IntegrableOn (density resonanceMinus) (Ioi (0 : ℝ)) :=
  density_int resonanceMinus radialResonanceMinus_contDiff_infty.continuous
    (fun r hr => resonanceMinus_abs_le_one r hr.le)

private theorem plus_int : IntegrableOn (density resonancePlus) (Ioi (0 : ℝ)) :=
  density_int resonancePlus radialResonancePlus_contDiff_infty.continuous
    (fun r hr => (resonancePlus_abs_le_half r hr.le).trans (by norm_num))

private theorem am_pos : 0 < aMinus :=
  density_pos resonanceMinus radialResonanceMinus_contDiff_infty.continuous
    minus_int radialResonanceMinus_half_ne_zero

private theorem ap_pos : 0 < aPlus := by
  unfold aPlus
  exact mul_pos (by norm_num) (density_pos resonancePlus
    radialResonancePlus_contDiff_infty.continuous plus_int radialResonancePlus_half_ne_zero)

/-- The manuscript's actual right and adjoint resonance vectors. -/
def rightMode (j : Fin 2) (r : ℝ) : Fin 2 → ℝ :=
  if j = 0 then ![resonancePlus r, 0] else ![0, resonanceMinus r]

def adjointMode (i : Fin 2) (r : ℝ) : Fin 2 → ℝ :=
  if i = 0 then ![resonanceMinus r, 0] else ![0, resonancePlus r]

def hamiltonianMultiplier (r : ℝ) : Mat :=
  !![0, -(bubble r ^ 2); 3 * bubble r ^ 2, 0]

def projectedBlock : Mat := fun i j =>
  ∫ r in Ioi (0 : ℝ),
    ∑ k : Fin 2, adjointMode i r k *
      ∑ l : Fin 2, hamiltonianMultiplier r k l * rightMode j r l

def M0 : Mat := !![0, -aMinus; aPlus, 0]

private theorem block_eq : projectedBlock = M0 := by
  ext i j
  fin_cases i <;> fin_cases j
  · simp [projectedBlock, M0, rightMode, adjointMode, hamiltonianMultiplier,
      Fin.sum_univ_two]
  · change (∫ r in Ioi (0 : ℝ), _) = -aMinus
    rw [aMinus, ← integral_neg]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro r _
    simp [rightMode, adjointMode, hamiltonianMultiplier, Fin.sum_univ_two, density]
    ring
  · change (∫ r in Ioi (0 : ℝ), _) = aPlus
    rw [aPlus, ← integral_const_mul]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro r _
    simp [rightMode, adjointMode, hamiltonianMultiplier, Fin.sum_univ_two, density]
    ring
  · simp [projectedBlock, M0, rightMode, adjointMode, hamiltonianMultiplier,
      Fin.sum_univ_two]

def freq : ℝ := Real.sqrt (aMinus * aPlus)

private theorem freq_pos : 0 < freq := Real.sqrt_pos.2 (mul_pos am_pos ap_pos)
private theorem freq_sq : freq ^ 2 = aMinus * aPlus :=
  Real.sq_sqrt (mul_nonneg am_pos.le ap_pos.le)

private theorem square_eq : M0 * M0 = (- (aMinus * aPlus)) • (1 : Mat) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [M0, Matrix.mul_apply, Fin.sum_univ_two]
  all_goals ring

/-- Explicit matrix from the original zero-mode block. -/
def rotation (theta : ℝ) : Mat :=
  Real.cos theta • (1 : Mat) + (Real.sin theta / freq) • M0

def angle (c : ℝ → ℝ) (s sigma : ℝ) : ℝ :=
  hartreeKappa * freq * ∫ t in sigma..s, c t

def fundamental (c : ℝ → ℝ) (s sigma : ℝ) : Mat :=
  rotation (angle c s sigma)

private theorem rotation_zero : rotation 0 = 1 := by
  simp [rotation]

private theorem rotation_mul (theta phi : ℝ) :
    rotation theta * rotation phi = rotation (theta + phi) := by
  have hne : freq ≠ 0 := freq_pos.ne'
  have he := freq_sq
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rotation, M0, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply,
      Real.sin_add, Real.cos_add] <;>
    field_simp [hne]
  all_goals
    first
    | rw [he]
      ring
    | ring

private theorem angle_deriv (c : ℝ → ℝ) (hc : Continuous c) (s sigma : ℝ) :
    HasDerivAt (fun u => angle c u sigma) (hartreeKappa * freq * c s) s := by
  have h := intervalIntegral.integral_hasDerivAt_right
    (hc.intervalIntegrable sigma s)
    hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt
  exact h.const_mul (hartreeKappa * freq)

private theorem fundamental_deriv (c : ℝ → ℝ) (hc : Continuous c) (s sigma : ℝ)
    (i j : Fin 2) :
    HasDerivAt (fun u => fundamental c u sigma i j)
      (hartreeKappa * c s * (M0 * fundamental c s sigma) i j) s := by
  have h := angle_deriv c hc s sigma
  have h1 := h.cos.mul_const ((1 : Mat) i j)
  have h2 := (h.sin.div_const freq).mul_const (M0 i j)
  have hh := h1.add h2
  have hne : freq ≠ 0 := freq_pos.ne'
  have hmul : M0 * rotation (angle c s sigma) =
      Real.cos (angle c s sigma) • M0 +
      (Real.sin (angle c s sigma) / freq) • (M0 * M0) := by
    unfold rotation
    rw [Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_one]
  change HasDerivAt (fun u => fundamental c u sigma i j) _ s
  convert hh using 1
  · rfl
  · change hartreeKappa * c s * (M0 * rotation (angle c s sigma)) i j = _
    rw [hmul, square_eq]
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    rw [← freq_sq]
    field_simp [hne]
    ring

private theorem entry_bound (theta : ℝ) (i j : Fin 2) :
    |rotation theta i j| ≤ 1 + (aMinus + aPlus) / freq := by
  have hI : |(1 : Mat) i j| ≤ 1 := by
    fin_cases i <;> fin_cases j <;> norm_num [Matrix.one_apply]
  have hM : |M0 i j| ≤ aMinus + aPlus := by
    fin_cases i <;> fin_cases j <;>
      simp [M0, abs_of_nonneg am_pos.le, abs_of_nonneg ap_pos.le] <;>
      linarith [am_pos, ap_pos]
  have hC := Real.abs_cos_le_one theta
  have hS := Real.abs_sin_le_one theta
  change |Real.cos theta * (1 : Mat) i j + (Real.sin theta / freq) * M0 i j| ≤ _
  calc
    _ ≤ |Real.cos theta * (1 : Mat) i j| + |(Real.sin theta / freq) * M0 i j| :=
      abs_add_le _ _
    _ = |Real.cos theta| * |(1 : Mat) i j| + (|Real.sin theta| / freq) * |M0 i j| := by
      rw [abs_mul, abs_mul, abs_div, abs_of_pos freq_pos]
    _ ≤ 1 * 1 + (1 / freq) * (aMinus + aPlus) := by
      exact add_le_add (mul_le_mul hC hI (abs_nonneg _) zero_le_one)
        (mul_le_mul (div_le_div_of_nonneg_right hS freq_pos.le) hM
          (abs_nonneg _) (one_div_nonneg.mpr freq_pos.le))
    _ = _ := by ring

/-- Full environment 39, using the actual W and threshold profiles.
The coefficient is any continuous time-dependent monopole, with no
assumption of integrability at infinity. The matrix ODE is expressed
entrywise, hence exactly in the finite-dimensional coordinate space. -/
theorem original39_slow_zero_block :
    IntegrableOn (density resonanceMinus) (Ioi (0 : ℝ)) ∧
    IntegrableOn (density resonancePlus) (Ioi (0 : ℝ)) ∧
    0 < aMinus ∧ 0 < aPlus ∧
    projectedBlock = M0 ∧
    M0 * M0 = (-(aMinus*aPlus)) • (1 : Mat) ∧
    (∀ c : ℝ → ℝ, Continuous c →
      (∀ s, fundamental c s s = 1) ∧
      (∀ s sigma tau, fundamental c s sigma * fundamental c sigma tau =
        fundamental c s tau) ∧
      (∀ s sigma i j, HasDerivAt (fun u => fundamental c u sigma i j)
        (hartreeKappa * c s * (M0 * fundamental c s sigma) i j) s) ∧
      (∃ C : ℝ, ∀ s sigma i j, |fundamental c s sigma i j| ≤ C)) := by
  refine ⟨minus_int, plus_int, am_pos, ap_pos, block_eq, square_eq, ?_⟩
  intro c hc
  refine ⟨?_, ?_, fundamental_deriv c hc, ?_⟩
  · intro s
    simpa [fundamental, angle] using rotation_zero
  · intro s sigma tau
    unfold fundamental
    rw [rotation_mul]
    congr 1
    have h := intervalIntegral.integral_add_adjacent_intervals
      (hc.intervalIntegrable (μ := volume) tau sigma)
      (hc.intervalIntegrable (μ := volume) sigma s)
    unfold angle
    linarith only [congrArg (fun x : ℝ => hartreeKappa * freq * x) h]
  · exact ⟨1+(aMinus+aPlus)/freq, fun s sigma i j =>
      entry_bound (angle c s sigma) i j⟩

#print axioms original39_slow_zero_block
end HBL.V7.Original39
