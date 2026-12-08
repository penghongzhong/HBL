import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.Tactic

/-! Far-field control for the three-dimensional generalized Hartree potential. -/
noncomputable section
open Filter MeasureTheory
open scoped Topology

namespace HBL.TypeIIDynamicSelection.HartreeTail

abbrev Space := EuclideanSpace ℝ (Fin 3)

/-- The physical coefficient and kernel used by the quadratic branch. -/
def kernel (x y : Space) : ℝ := (3 / Real.pi ^ 2) / ‖x - y‖ ^ 2

def farPotential (u : Space → ℂ) (R : ℝ) (x : Space) : ℝ :=
  ∫ y in {y : Space | R ≤ ‖y‖}, kernel x y * ‖u y‖ ^ 4

theorem kernel_nonneg (x y : Space) : 0 ≤ kernel x y := by
  unfold kernel
  positivity

theorem kernel_le_far {x y : Space} {R : ℝ} (hR : 0 < R)
    (hx : ‖x‖ ≤ R / 2) (hy : R ≤ ‖y‖) :
    kernel x y ≤ 12 / (Real.pi ^ 2 * R ^ 2) := by
  have hn : R / 2 ≤ ‖x - y‖ := by
    have h := norm_sub_norm_le y x
    rw [norm_sub_rev] at h
    linarith
  have hp : 0 < ‖x - y‖ := by linarith
  have hs := sq_le_sq' (by linarith : -(‖x - y‖) ≤ R / 2) hn
  unfold kernel
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have heq : (3 / Real.pi ^ 2) * (Real.pi ^ 2 * R ^ 2) = 3 * R ^ 2 := by
    field_simp [Real.pi_ne_zero]
  rw [heq]
  nlinarith

private theorem densityFacts (u : Space → ℂ) (hu : AEStronglyMeasurable u)
    (h₂ : Integrable (fun y => ‖u y‖ ^ 2))
    (h₆ : Integrable (fun y => ‖u y‖ ^ 6)) :
    Integrable (fun y => ‖u y‖ ^ 4) ∧
      (∫ y, ‖u y‖ ^ 4) ≤ Real.sqrt (∫ y, ‖u y‖ ^ 2) * Real.sqrt (∫ y, ‖u y‖ ^ 6) := by
  have ha : MemLp (fun y => ‖u y‖) 2 volume :=
    (memLp_two_iff_integrable_sq hu.norm).2 h₂
  have hb : MemLp (fun y => ‖u y‖ ^ 3) 2 volume :=
    (memLp_two_iff_integrable_sq (hu.norm.pow 3)).2 (by simpa only [Pi.pow_apply, ← pow_mul] using h₆)
  have he : ∀ y : Space, ‖u y‖ * ‖u y‖ ^ 3 = ‖u y‖ ^ 4 := by intro y; ring
  constructor
  · have hi : Integrable (fun y => ‖u y‖ * ‖u y‖ ^ 3) := ha.integrable_mul hb
    simpa only [he] using hi
  · have h := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := (volume : Measure Space))
        Real.HolderConjugate.two_two
        (Eventually.of_forall (fun y => norm_nonneg (u y)))
        (Eventually.of_forall (fun y => pow_nonneg (norm_nonneg (u y)) 3))
        (by simpa using ha) (by simpa using hb)
    rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow]
    simpa only [he, Real.rpow_two, ← pow_mul, Nat.reduceMul] using h

/-- The far contribution as a genuine, absolutely convergent integral with an
explicit bound uniform in the observation point on the half-radius ball. -/
theorem farPotential_bound (u : Space → ℂ) (hu : AEStronglyMeasurable u)
    (h₂ : Integrable (fun y => ‖u y‖ ^ 2))
    (h₆ : Integrable (fun y => ‖u y‖ ^ 6))
    {R : ℝ} (hR : 0 < R) {x : Space} (hx : ‖x‖ ≤ R / 2) :
    IntegrableOn (fun y => kernel x y * ‖u y‖ ^ 4) {y : Space | R ≤ ‖y‖} ∧
    0 ≤ farPotential u R x ∧
    farPotential u R x ≤ 12 / (Real.pi ^ 2 * R ^ 2) *
      (Real.sqrt (∫ y, ‖u y‖ ^ 2) * Real.sqrt (∫ y, ‖u y‖ ^ 6)) := by
  let A : ℝ := 12 / (Real.pi ^ 2 * R ^ 2)
  let s := {y : Space | R ≤ ‖y‖}
  have hs : MeasurableSet s := measurableSet_le measurable_const continuous_norm.measurable
  have hA : 0 ≤ A := by unfold A; positivity
  obtain ⟨h₄,hcs⟩ := densityFacts u hu h₂ h₆
  have hker : Measurable (kernel x) := by unfold kernel; fun_prop
  have hpos : ∀ y, 0 ≤ kernel x y * ‖u y‖ ^ 4 := fun y =>
    mul_nonneg (kernel_nonneg _ _) (by positivity)
  have hmajor : ∀ᵐ y ∂volume.restrict s, kernel x y * ‖u y‖^4 ≤ A * ‖u y‖^4 := by
    filter_upwards [ae_restrict_mem hs] with y hy
    exact mul_le_mul_of_nonneg_right (kernel_le_far hR hx hy) (by positivity)
  have hdom := (h₄.const_mul A).integrableOn (s := s)
  have hi : IntegrableOn (fun y => kernel x y * ‖u y‖^4) s := by
    apply hdom.mono' (hker.aestronglyMeasurable.mul ((hu.norm.pow 4).restrict))
    filter_upwards [hmajor] with y hy
    change ‖kernel x y * ‖u y‖ ^ 4‖ ≤ A * ‖u y‖ ^ 4
    simpa only [Real.norm_of_nonneg (hpos y)] using hy
  refine ⟨hi, integral_nonneg hpos, ?_⟩
  calc
    farPotential u R x ≤ ∫ y in s, A * ‖u y‖^4 := integral_mono_ae hi hdom hmajor
    _ = A * ∫ y in s, ‖u y‖^4 := integral_const_mul _ _
    _ ≤ A * ∫ y, ‖u y‖^4 := mul_le_mul_of_nonneg_left
      (setIntegral_le_integral h₄ (Eventually.of_forall fun y => by positivity)) hA
    _ ≤ _ := mul_le_mul_of_nonneg_left hcs hA

/-- Every family with uniform mass and sixth-power density bounds has tails
vanishing uniformly on all half-radius balls, including fixed compact sets. -/
theorem farPotential_uniform {ι : Type*} (u : ι → Space → ℂ)
    (hu : ∀ i, AEStronglyMeasurable (u i))
    (h₂ : ∀ i, Integrable (fun y => ‖u i y‖ ^ 2))
    (h₆ : ∀ i, Integrable (fun y => ‖u i y‖ ^ 6))
    {M E : ℝ} (hM : ∀ i, (∫ y, ‖u i y‖ ^ 2) ≤ M)
    (hE : ∀ i, (∫ y, ‖u i y‖ ^ 6) ≤ E) :
    ∀ ε : ℝ, 0 < ε → ∃ R₀ : ℝ, 0 < R₀ ∧ ∀ R ≥ R₀, ∀ i x, ‖x‖ ≤ R / 2 →
      |farPotential (u i) R x| < ε := by
  intro ε hε
  let C := 12 / Real.pi ^ 2 * (Real.sqrt M * Real.sqrt E)
  have hC : 0 ≤ C := by unfold C; positivity
  refine ⟨1 + C / ε, by positivity, ?_⟩
  intro R hR i x hx
  have hR1 : 1 ≤ R := by linarith [div_nonneg hC hε.le]
  have hRpos : 0 < R := by linarith
  obtain ⟨_,hp,hb⟩ := farPotential_bound _ (hu i) (h₂ i) (h₆ i) hRpos hx
  rw [abs_of_nonneg hp]
  have hnorm := mul_le_mul (Real.sqrt_le_sqrt (hM i)) (Real.sqrt_le_sqrt (hE i))
    (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hmul := mul_le_mul_of_nonneg_left hnorm
    (show 0 ≤ 12 / (Real.pi ^ 2 * R ^ 2) by positivity)
  have heq : 12 / (Real.pi ^ 2 * R ^ 2) * (Real.sqrt M * Real.sqrt E) = C / R ^ 2 := by
    unfold C
    ring
  apply lt_of_le_of_lt (hb.trans (hmul.trans_eq heq))
  apply (div_lt_iff₀ (by positivity : 0 < R ^ 2)).2
  have hz : C / ε < R := by linarith
  have hCR := (div_lt_iff₀ hε).1 hz
  have hRR : R ≤ R ^ 2 := by nlinarith [mul_nonneg hRpos.le (sub_nonneg.mpr hR1)]
  exact hCR.trans_le (by simpa only [mul_comm R ε] using mul_le_mul_of_nonneg_left hRR hε.le)

end HBL.TypeIIDynamicSelection.HartreeTail
#print axioms HBL.TypeIIDynamicSelection.HartreeTail.kernel_le_far
#print axioms HBL.TypeIIDynamicSelection.HartreeTail.farPotential_bound
#print axioms HBL.TypeIIDynamicSelection.HartreeTail.farPotential_uniform
