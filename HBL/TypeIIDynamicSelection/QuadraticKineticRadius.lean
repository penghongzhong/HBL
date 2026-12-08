import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic

/-! Recover the concentration length from the radial kinetic energy of a field.
The error is imposed on the measured energy profile only at radii between
one half and twice the proposed length. -/

noncomputable section
open Set MeasureTheory
open scoped Interval

namespace HBL.TypeIIDynamicSelection.QuadraticKineticRadius

/-- Radial density of the three-dimensional kinetic energy for W(r)=(1+r²)^(-1/2). -/
def groundDensity (r : ℝ) : ℝ := 4 * Real.pi * r ^ 4 / (1 + r ^ 2) ^ 3

def groundEnergy (q : ℝ) : ℝ := ∫ r in (0 : ℝ)..q, groundDensity r

def slopeFloor : ℝ := 16 * Real.pi / 125

private theorem density_continuous : Continuous groundDensity := by
  unfold groundDensity
  exact (by fun_prop : Continuous (fun r : ℝ => 4 * Real.pi * r ^ 4)).div
    (by fun_prop) (fun r => by positivity)

theorem groundDensity_lower {r : ℝ} (hr : r ∈ Icc (1/2 : ℝ) 2) :
    slopeFloor ≤ groundDensity r := by
  have h2 : r^2 ≤ 4 := by nlinarith [mul_nonneg (sub_nonneg.mpr hr.2) (show 0 ≤ 2+r by linarith [hr.1])]
  have fact : 0 ≤ (2*r-1)*(2*r+1)*(4+28*r^2-r^4) := by
    have h4 : r^2*r^2 ≤ 4*r^2 := mul_le_mul_of_nonneg_right h2 (sq_nonneg r)
    exact mul_nonneg (mul_nonneg (by linarith [hr.1]) (by linarith [hr.1]))
      (by nlinarith [sq_nonneg r])
  unfold slopeFloor groundDensity
  apply (le_div_iff₀ (by positivity)).mpr
  nlinarith [mul_nonneg Real.pi_pos.le fact]

private theorem secant {a b : ℝ} (ha : 1/2 ≤ a) (hab : a ≤ b) (hb : b ≤ 2) :
    slopeFloor * (b-a) ≤ groundEnergy b - groundEnergy a := by
  have hi (p q : ℝ) : IntervalIntegrable groundDensity volume p q :=
    density_continuous.intervalIntegrable p q
  have hsub : groundEnergy b - groundEnergy a = ∫ x in a..b, groundDensity x := by
    unfold groundEnergy
    linarith [intervalIntegral.integral_add_adjacent_intervals (hi 0 a) (hi a b)]
  rw [hsub]
  have h := intervalIntegral.integral_mono_on hab
    (f := fun _ : ℝ => slopeFloor) (g := groundDensity) intervalIntegrable_const (hi a b)
    (fun r hr => groundDensity_lower ⟨ha.trans hr.1, hr.2.trans hb⟩)
  simpa [mul_comm] using h

/-- The actual observed radius is the first radius whose kinetic energy
reaches the unit-scale ground-state threshold. -/
def firstRadius (E : ℝ → ℝ) : ℝ := sInf {r : ℝ | 0 < r ∧ groundEnergy 1 ≤ E r}

/-- Quantitative inversion, uniform in the length and valid for every
nondecreasing measured energy profile on positive radii. -/
theorem firstRadius_relative_error (E : ℝ → ℝ) {ℓ ε : ℝ}
    (hℓ : 0 < ℓ) (hε : 0 < ε) (hsmall : 4*ε ≤ slopeFloor)
    (hmono : MonotoneOn E (Ioi 0))
    (hprofile : ∀ q ∈ Icc (1/2 : ℝ) 2, |E (q*ℓ) - groundEnergy q| ≤ ε) :
    |firstRadius E / ℓ - 1| ≤ 2*ε/slopeFloor := by
  let d := 2*ε/slopeFloor
  have hm : 0 < slopeFloor := by unfold slopeFloor; positivity
  have hd : 0 < d := by dsimp [d]; positivity
  have hhalf : d ≤ 1/2 := by
    dsimp [d]
    apply (div_le_iff₀ hm).2
    linarith
  have hprod : slopeFloor*d = 2*ε := by dsimp [d]; field_simp
  have hlow : 1-d ∈ Icc (1/2 : ℝ) 2 := ⟨by linarith, by linarith⟩
  have hhigh : 1+d ∈ Icc (1/2 : ℝ) 2 := ⟨by linarith, by linarith⟩
  have hleft : E ((1-d)*ℓ) < groundEnergy 1 := by
    have hs := secant hlow.1 (show 1-d ≤ 1 by linarith) (show (1:ℝ) ≤ 2 by norm_num)
    have he := (abs_le.mp (hprofile (1-d) hlow)).2
    nlinarith
  have hright : groundEnergy 1 ≤ E ((1+d)*ℓ) := by
    have hs := secant (show (1/2:ℝ) ≤ 1 by norm_num) (show 1 ≤ 1+d by linarith) hhigh.2
    have he := (abs_le.mp (hprofile (1+d) hhigh)).1
    nlinarith
  let A := {r : ℝ | 0 < r ∧ groundEnergy 1 ≤ E r}
  have hiA : (1+d)*ℓ ∈ A := ⟨by positivity, hright⟩
  have hlo : (1-d)*ℓ ≤ sInf A := by
    apply le_csInf ⟨_, hiA⟩
    intro r hr
    by_contra! hlt
    have hpred : E r ≤ E ((1-d)*ℓ) :=
      hmono hr.1 (mul_pos (by linarith) hℓ) hlt.le
    exact (not_lt_of_ge hr.2) (hpred.trans_lt hleft)
  have hhi : sInf A ≤ (1+d)*ℓ :=
    csInf_le ⟨0, fun x hx => hx.1.le⟩ hiA
  change |sInf A / ℓ - 1| ≤ d
  rw [abs_le]
  have hlo' := (le_div_iff₀ hℓ).2 hlo
  have hhi' := (div_le_iff₀ hℓ).2 hhi
  constructor <;> linarith

/-- Angularly integrated physical kinetic-energy density for a complex radial derivative. -/
def kineticDensity (v : ℝ → ℂ) (r : ℝ) : ℝ := 4*Real.pi*r^2*‖v r‖^2

def kineticEnergy (v : ℝ → ℂ) (R : ℝ) : ℝ := ∫ r in (0:ℝ)..R, kineticDensity v r

theorem kineticRadius_relative_error (v : ℝ → ℂ) {ℓ ε : ℝ}
    (hi : ∀ a b : ℝ, 0 ≤ a → a ≤ b → IntervalIntegrable (kineticDensity v) volume a b)
    (hℓ : 0 < ℓ) (hε : 0 < ε) (hsmall : 4*ε ≤ slopeFloor)
    (hprofile : ∀ q ∈ Icc (1/2 : ℝ) 2, |kineticEnergy v (q*ℓ) - groundEnergy q| ≤ ε) :
    |firstRadius (kineticEnergy v) / ℓ - 1| ≤ 2*ε/slopeFloor := by
  apply firstRadius_relative_error _ hℓ hε hsmall _ hprofile
  intro a ha b hb hab
  have hle : 0 ≤ ∫ r in a..b, kineticDensity v r :=
    intervalIntegral.integral_nonneg hab fun x _ => by unfold kineticDensity; positivity
  have hadd := intervalIntegral.integral_add_adjacent_intervals
    (hi 0 a le_rfl (le_of_lt ha)) (hi a b (le_of_lt ha) hab)
  unfold kineticEnergy
  linarith

#print axioms groundDensity_lower
#print axioms firstRadius_relative_error
#print axioms kineticRadius_relative_error
end HBL.TypeIIDynamicSelection.QuadraticKineticRadius
