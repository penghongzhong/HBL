import HBL.TypeIIDynamicSelection.ActualHartreeComplexTaylorBubbleBound
import Mathlib.Tactic

/-! The off-support imaginary block of the physical Hartree Hessian on
`W + i b B`. The radial potential already includes the Hartree normalization. -/

noncomputable section
open Set MeasureTheory
namespace HBL.TypeIIDynamicSelection.PhaseHessianSlowCorrection
open HBL.Modulation HBL.Modulation.Monopole HBL.Modulation.AffineTail

def phaseField (B : ℝ → ℝ) (b x : ℝ) : ℂ := ⟨bubble x, b * B x⟩

def densityZero (f : ℝ → ℝ) (x : ℝ) : ℝ := 4 * bubble x ^ 3 * f x

def densityTwo (B f : ℝ → ℝ) (x : ℝ) : ℝ := 4 * bubble x * B x ^ 2 * f x

def slowResponse (B f : ℝ → ℝ) (r : ℝ) : ℝ :=
  bubble r ^ 2 * B r * radialHartreePotential (densityZero f) r

private theorem compact_bubble_envelope (F : ℝ → ℝ)
    (hc : Continuous F) (hs : HasCompactSupport F) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ x : ℝ, |F x| ≤ A * bubble x ^ 4 := by
  have hp (x : ℝ) : 0 < bubble x ^ 4 := by unfold bubble; positivity
  have hq : Continuous (fun x => F x / bubble x ^ 4) :=
    hc.div (bubble_contDiff_infty.continuous.pow 4) (fun x => (hp x).ne')
  obtain ⟨M, hM⟩ := hs.exists_bound_of_continuousOn hq.continuousOn
  refine ⟨max M 0, le_max_right _ _, fun x => ?_⟩
  by_cases hx : x ∈ tsupport F
  · have h := hM x hx
    change ‖F x / bubble x ^ 4‖ ≤ M at h
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (hp x)] at h
    exact (div_le_iff₀ (hp x)).mp (h.trans (le_max_left _ _))
  · have hz : F x = 0 := by
      by_contra hn
      exact hx (subset_closure (show x ∈ Function.support F from hn))
    rw [hz, abs_zero]
    exact mul_nonneg (le_max_right _ _) (hp x).le

private theorem density_rows (B f : ℝ → ℝ) (hB : Continuous B)
    (hf : Continuous f) (hs : HasCompactSupport f) :
    ∃ A₀ A₂ : ℝ, 0 ≤ A₀ ∧ 0 ≤ A₂ ∧ ∀ r : ℝ, 0 < r →
      (IntegrableOn (fun x => x * hartreeRadialLog r x * densityZero f x) (Ioi 0) ∧
        |radialHartreePotential (densityZero f) r| ≤ 3 * A₀ * bubble r ^ 2) ∧
      (IntegrableOn (fun x => x * hartreeRadialLog r x * densityTwo B f x) (Ioi 0) ∧
        |radialHartreePotential (densityTwo B f) r| ≤ 3 * A₂ * bubble r ^ 2) := by
  have hW := bubble_contDiff_infty.continuous
  have hc₀ : Continuous (densityZero f) :=
    (continuous_const.mul (hW.pow 3)).mul hf
  have hc₂ : Continuous (densityTwo B f) :=
    ((continuous_const.mul hW).mul (hB.pow 2)).mul hf
  have hs₀ : HasCompactSupport (densityZero f) := hs.mul_left
  have hs₂ : HasCompactSupport (densityTwo B f) := hs.mul_left
  obtain ⟨A₀, hA₀, h₀⟩ := compact_bubble_envelope _ hc₀ hs₀
  obtain ⟨A₂, hA₂, h₂⟩ := compact_bubble_envelope _ hc₂ hs₂
  exact ⟨A₀, A₂, hA₀, hA₂, fun _ hr =>
    ⟨actual_Hartree_bubble_four_potential_domination _ hc₀.measurable hA₀ (fun x _ => h₀ x) hr,
     actual_Hartree_bubble_four_potential_domination _ hc₂.measurable hA₂ (fun x _ => h₂ x) hr⟩⟩

private theorem density_linear (B f : ℝ → ℝ) (b x : ℝ) :
    actualHartreeComplexDensityLinear (phaseField B b x) (f x : ℂ) =
      densityZero f x + b ^ 2 * densityTwo B f x := by
  simp only [actualHartreeComplexDensityLinear, actualHartreeComplexRealPair,
    Complex.sq_norm, Complex.normSq_apply, phaseField, densityZero, densityTwo,
    Complex.ofReal_re, Complex.ofReal_im]
  ring

private theorem potential_split (B f : ℝ → ℝ) (b r : ℝ)
    (h₀ : IntegrableOn (fun x => x * hartreeRadialLog r x * densityZero f x) (Ioi 0))
    (h₂ : IntegrableOn (fun x => x * hartreeRadialLog r x * densityTwo B f x) (Ioi 0)) :
    radialHartreePotential (fun x => actualHartreeComplexDensityLinear
      (phaseField B b x) (f x : ℂ)) r =
      radialHartreePotential (densityZero f) r + b ^ 2 * radialHartreePotential (densityTwo B f) r := by
  have hi : (∫ x in Ioi (0 : ℝ), x * hartreeRadialLog r x *
        actualHartreeComplexDensityLinear (phaseField B b x) (f x : ℂ)) =
      (∫ x in Ioi (0 : ℝ), x * hartreeRadialLog r x * densityZero f x) +
        b ^ 2 * ∫ x in Ioi (0 : ℝ), x * hartreeRadialLog r x * densityTwo B f x := by
    calc
      _ = ∫ x in Ioi (0 : ℝ), (x * hartreeRadialLog r x * densityZero f x +
            b ^ 2 * (x * hartreeRadialLog r x * densityTwo B f x)) := by
        apply integral_congr_ae
        filter_upwards with x
        rw [density_linear]
        ring
      _ = _ := by rw [integral_add h₀ (h₂.const_mul (b ^ 2)), integral_const_mul]
  unfold radialHartreePotential
  rw [hi]
  ring

/-- Exact response at any positive observation radius where the real input vanishes.
Both physical density rows are absolutely integrable for continuous compact tests. -/
theorem off_support_expansion (B f : ℝ → ℝ) (hB : Continuous B)
    (hf : Continuous f) (hs : HasCompactSupport f) (b r : ℝ) (hr : 0 < r) (hz : f r = 0) :
    (actualHartreeComplexLinearization (phaseField B b) (fun x => (f x : ℂ)) r).im -
        b * slowResponse B f r =
      b ^ 3 * (B r ^ 3 * radialHartreePotential (densityZero f) r +
        bubble r ^ 2 * B r * radialHartreePotential (densityTwo B f) r) +
      b ^ 5 * (B r ^ 3 * radialHartreePotential (densityTwo B f) r) := by
  obtain ⟨_, _, _, _, hrows⟩ := density_rows B f hB hf hs
  have h := hrows r hr
  have hobs : (actualHartreeComplexLinearization (phaseField B b) (fun x => (f x : ℂ)) r).im =
      radialHartreePotential (fun x => actualHartreeComplexDensityLinear
        (phaseField B b x) (f x : ℂ)) r * (bubble r ^ 2 + (b * B r) ^ 2) * (b * B r) := by
    simp [actualHartreeComplexLinearization, actualHartreeComplexCubicLinear,
      actualHartreeComplexRealPair, actualHartreeComplexCubic, hz, Complex.mul_im,
      phaseField, Complex.sq_norm, Complex.normSq_apply]
    ring
  rw [hobs, potential_split B f b r h.1.1 h.2.1]
  unfold slowResponse
  ring

/-- For a cut-off phase core the complete background row in the local
part of the linearization also converges, even at radii in the input support. -/
theorem cutoff_background_row_integrable (B : ℝ → ℝ) (hB : Continuous B)
    (hs : HasCompactSupport B) (b r : ℝ) (hr : 0 < r) :
    IntegrableOn (fun x => x * hartreeRadialLog r x * ‖phaseField B b x‖ ^ 4) (Ioi 0) := by
  let G (x : ℝ) := (2 * b ^ 2 * bubble x ^ 2 * B x + b ^ 4 * B x ^ 3) * B x
  have hW := bubble_contDiff_infty.continuous
  have hG : Continuous G := by dsimp [G]; fun_prop
  have hsG : HasCompactSupport G := hs.mul_left
  obtain ⟨A, hA, he⟩ := compact_bubble_envelope _ hG hsG
  have h0 := (actual_Hartree_bubble_four_potential_domination
    (fun x => bubble x ^ 4) (hW.pow 4).measurable (by norm_num : (0:ℝ) ≤ 1)
    (fun x _ => by rw [abs_of_nonneg (by positivity), one_mul]) hr).1
  have h1 := (actual_Hartree_bubble_four_potential_domination
    G hG.measurable hA (fun x _ => he x) hr).1
  apply (h0.add h1).congr
  filter_upwards with x
  change x * hartreeRadialLog r x * bubble x ^ 4 + x * hartreeRadialLog r x * G x =
    x * hartreeRadialLog r x * ‖phaseField B b x‖ ^ 4
  rw [show ‖phaseField B b x‖ ^ 4 = (‖phaseField B b x‖ ^ 2) ^ 2 by ring]
  simp only [G, Complex.sq_norm, Complex.normSq_apply, phaseField]
  ring

/-- A uniform cubic bound after subtraction on any compact set of positive
observation radii outside the real test; B only needs continuity and may grow at infinity. -/
theorem compact_off_support_cubic_bound (B f : ℝ → ℝ) (hB : Continuous B)
    (hf : Continuous f) (hs : HasCompactSupport f) (K : Set ℝ) (hK : IsCompact K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ b : ℝ, |b| ≤ 1 → ∀ r ∈ K, 0 < r → f r = 0 →
      |(actualHartreeComplexLinearization (phaseField B b) (fun x => (f x : ℂ)) r).im -
        b * slowResponse B f r| ≤ |b| ^ 3 * C := by
  obtain ⟨A₀, A₂, hA₀, hA₂, hrows⟩ := density_rows B f hB hf hs
  let G (r : ℝ) := |B r| ^ 3 * (3 * A₀ * bubble r ^ 2) +
      bubble r ^ 2 * |B r| * (3 * A₂ * bubble r ^ 2) +
      |B r| ^ 3 * (3 * A₂ * bubble r ^ 2)
  have hW := bubble_contDiff_infty.continuous
  have hG : Continuous G := by dsimp [G]; fun_prop
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hG.continuousOn
  refine ⟨max M 0, le_max_right _ _, fun b hb r hrK hr hz => ?_⟩
  obtain ⟨⟨_, hp₀⟩, ⟨_, hp₂⟩⟩ := hrows r hr
  let P := radialHartreePotential (densityZero f) r
  let Q := radialHartreePotential (densityTwo B f) r
  let a := B r ^ 3 * P + bubble r ^ 2 * B r * Q
  let c := B r ^ 3 * Q
  have ha : |a| ≤ |B r| ^ 3 * (3 * A₀ * bubble r ^ 2) +
      bubble r ^ 2 * |B r| * (3 * A₂ * bubble r ^ 2) := by
    dsimp [a]
    refine (abs_add_le _ _).trans ?_
    simp only [abs_mul, abs_pow, sq_abs]
    exact add_le_add (mul_le_mul_of_nonneg_left hp₀ (by positivity))
      (mul_le_mul_of_nonneg_left hp₂ (by positivity))
  have hc : |c| ≤ |B r| ^ 3 * (3 * A₂ * bubble r ^ 2) := by
    dsimp [c]
    rw [abs_mul, abs_pow]
    exact mul_le_mul_of_nonneg_left hp₂ (by positivity)
  have hb₂ : |b| ^ 2 ≤ 1 := by nlinarith only [mul_nonneg (sub_nonneg.mpr hb) (by positivity : 0 ≤ 1 + |b|)]
  have hGle : G r ≤ max M 0 :=
    (le_abs_self _).trans ((hM r hrK).trans (le_max_left _ _))
  rw [off_support_expansion B f hB hf hs b r hr hz]
  change |b ^ 3 * a + b ^ 5 * c| ≤ _
  rw [show b ^ 3 * a + b ^ 5 * c = b ^ 3 * (a + b ^ 2 * c) by ring, abs_mul, abs_pow]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  calc
    |a + b ^ 2 * c| ≤ |a| + |b ^ 2 * c| := abs_add_le _ _
    _ ≤ |a| + |c| := by
      rw [abs_mul, abs_pow]
      exact add_le_add_left (mul_le_of_le_one_left (abs_nonneg c) hb₂) _
    _ ≤ G r := add_le_add ha hc
    _ ≤ _ := hGle

#print axioms cutoff_background_row_integrable
#print axioms off_support_expansion
#print axioms compact_off_support_cubic_bound
end HBL.TypeIIDynamicSelection.PhaseHessianSlowCorrection
