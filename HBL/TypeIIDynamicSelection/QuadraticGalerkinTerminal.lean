import HBL.TypeIIDynamicSelection.QuadraticGalerkinHierarchy
import HBL.TypeIIDynamicSelection.QuadraticWeakTube
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-! Smooth terminal shells realized in the same hierarchy as the weak
Hartree tests, at every positive scale. -/
noncomputable section
open Set MeasureTheory Filter
open scoped Topology BigOperators
namespace HBL.TypeIIDynamicSelection.QuadraticGalerkinTerminal
open TerminalMassRigidity QuadraticTypeII QuadraticGalerkinTests QuadraticGalerkinHierarchy
open QuadraticGalerkinHartree QuadraticGalerkinFlow

def shell (l r : ℝ) : ℝ :=
  (Real.sqrt l)⁻¹ * Real.smoothTransition (4*(l*r)-2) *
    (1-Real.smoothTransition (l*r-1))

private theorem shell_zero {l r : ℝ} (h : l*r≤1/2 ∨ 2≤l*r) : shell l r=0 := by
  rcases h with h|h
  · simp [shell,Real.smoothTransition.zero_of_nonpos (show 4*(l*r)-2≤0 by linarith)]
  · simp [shell,Real.smoothTransition.one_of_one_le (show 1≤l*r-1 by linarith)]

theorem shell_test {l : ℝ} (hl : 0<l) : Test (shell l) := by
  have sub : tsupport (shell l) ⊆ Icc ((1/2)/l) (2/l) := by
    apply closure_minimal _ isClosed_Icc
    intro r hr
    by_contra! bad
    have hz : shell l r=0 := by
      apply shell_zero
      by_cases hlo : r<(1/2)/l
      · exact Or.inl (by rw [mul_comm]; exact ((lt_div_iff₀ hl).1 hlo).le)
      · exact Or.inr (by rw [mul_comm]; exact (div_le_iff₀ hl).1 (le_of_not_ge (fun hu => bad ⟨le_of_not_gt hlo,hu⟩)))
    exact hr hz
  refine ⟨?_,isCompact_Icc.of_isClosed_subset (isClosed_tsupport _) sub,fun r h => lt_of_lt_of_le (by positivity : 0<(1/2)/l) (sub h).1⟩
  unfold shell
  fun_prop

private theorem shell_core {l : ℝ} (hl : 0<l) : shell l l⁻¹=(Real.sqrt l)⁻¹ := by
  simp [shell,mul_inv_cancel₀ hl.ne',Real.smoothTransition.one_of_one_le (show (1:ℝ)≤4-2 by norm_num)]

private theorem model_rep {φ : ℝ → ℝ} {j n : ℕ} (hj : j<n) (hφ : φ=family j) :
    ∃ z : Fin (count n) → ℂ, ∀ r, energyPrimitive (model (frame n) z) r=(φ r:ℂ) := by
  obtain ⟨c,h⟩ := represented n ⟨j,hj⟩
  refine ⟨fun i => (c i:ℂ),?_⟩
  intro r
  rw [primitive_model,hφ,h r]
  simp only [massField,Complex.ofReal_sum,Complex.ofReal_mul]

/-- With any prescribed depth, one can move farther out in the same nested
Galerkin spaces and place the physical threshold at width 1/l. The probe is
uniformly below threshold outside the half-to-double annulus. -/
theorem terminal_detection {l : ℝ} (hl : 0<l) (N : ℕ) :
    ∃ n≥N, ∃ z : Fin (count n) → ℂ,
      1/2 ≤ probe (energyPrimitive (model (frame n) z)) l⁻¹ ∧
      ∀ r : ℝ, 0<r → (l*r<1/2 ∨ 2<l*r) →
        probe (energyPrimitive (model (frame n) z)) r ≤ 1/8 := by
  obtain ⟨k,hs,hd⟩ := dense_tests (shell_test hl)
  let ε := Real.sqrt (lower k)/8
  have he : 0<ε := by dsimp [ε]; positivity [lower_pos k]
  obtain ⟨j,hj,app⟩ := hd ε he
  let n := max N (j+1)
  have jn : j<n := lt_of_lt_of_le (Nat.lt_succ_self j) (le_max_right _ _)
  obtain ⟨z,rep⟩ := model_rep (φ:=family j) jn rfl
  have err (r : ℝ) (hr : 0<r) : |shell l r-family j r|/Real.sqrt r ≤ 1/8 := by
    by_cases h : r∈QuadraticGalerkinTests.window k
    · apply (div_le_iff₀ (Real.sqrt_pos.mpr hr)).2
      have hm := Real.sqrt_le_sqrt h.1
      have hb := (app r h).1
      dsimp [ε] at hb
      linarith
    · have h₁ := image_eq_zero_of_notMem_tsupport (fun p => h (hs p))
      have h₂ := image_eq_zero_of_notMem_tsupport (fun p => h (hj p))
      rw [h₁,h₂]
      norm_num
  have pr (r : ℝ) : probe (energyPrimitive (model (frame n) z)) r =
      |family j r|/Real.sqrt r := by rw [probe,rep,Complex.norm_real,Real.norm_eq_abs]
  refine ⟨n,le_max_left _ _,z,?_,?_⟩
  · rw [pr]
    have a := err l⁻¹ (inv_pos.mpr hl)
    rw [shell_core hl] at a
    rw [Real.sqrt_inv] at a ⊢
    have hp : 0<(Real.sqrt l)⁻¹ := by positivity
    apply (le_div_iff₀ hp).2
    have m := (abs_le.mp ((div_le_iff₀ hp).1 a)).2
    linarith [le_abs_self (family j l⁻¹)]
  · intro r hr hout
    have h := err r hr
    rw [shell_zero (hout.imp le_of_lt le_of_lt),zero_sub,abs_neg] at h
    rwa [pr]

#print axioms terminal_detection
end HBL.TypeIIDynamicSelection.QuadraticGalerkinTerminal
