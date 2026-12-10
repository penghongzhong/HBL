module
public import HBL.V7.Original45Mask
import all HBL.V7.Original35Corrected
@[expose] public section
noncomputable section
open MeasureTheory Set Filter
namespace HBL.V7.Item45
open Item35 Item40 Original32

/-- A separated source at normalized distance b. The mass can grow
as fast as s^p, independently of the chosen multipole depth. -/
structure Far (f : ℝ → ℂ) (s β p b C : ℝ) : Prop where
  sep : 6 ≤ b
  gap : s^β ≤ b
  ext : ∀ ρ ∈ Ioo 0 b, f ρ = 0
  int : IntegrableOn f (Ioi b)
  mass : (∫ ρ in Ioi b, ‖f ρ‖) ≤ C*s^p

variable {s β p b C : ℝ} {f : ℝ → ℂ}

theorem Far.moment (hf : Far f s β p b C) (hs : 1 ≤ s)
    (hC : 0 ≤ C) (J : ℕ) (hp : p ≤ β * (2*(J:ℝ)+2)) :
    absoluteMoment J b f ≤ C := by
  have hb : 0 < b := by linarith [hf.sep]
  have h : 0 < s := by linarith
  have hg := pow_le_pow_left₀ (by positivity) hf.gap (2*J+2)
  rw [← Real.rpow_mul_natCast h.le] at hg
  have hk : s^p ≤ b^(2*J+2) := (Real.rpow_le_rpow_of_exponent_le hs (by
    push_cast
    exact hp : p ≤ β * ((2*J+2:ℕ) : ℝ))).trans hg
  calc
    absoluteMoment J b f ≤ ∫ ρ in Ioi b, (b⁻¹)^(2*J+2) * ‖f ρ‖ := by
      refine setIntegral_mono_on (absoluteMoment_integrable hb hf.int J)
        (hf.int.norm.const_mul _) measurableSet_Ioi ?_
      intro ρ hρ
      have hh := hb.trans (mem_Ioi.mp hρ)
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
        ((inv_le_inv₀ hh hb).mpr hρ.le) _) (norm_nonneg _)
    _ ≤ C := by
      rw [integral_const_mul,inv_pow,inv_mul_le_iff₀ (by positivity)]
      exact hf.mass.trans ((mul_le_mul_of_nonneg_left hk hC).trans_eq (mul_comm _ _))

def farConstant (J : ℕ) := (errorConstant J 0 + errorConstant J 1 +
  errorConstant J 2)*3^(2*J+2)

theorem farConstant_pos (J : ℕ) : 0 < farConstant J := by
  have h := errorConstant_pos J
  unfold farConstant
  exact mul_pos (add_pos (add_pos (h 0) (h 1)) (h 2)) (by positivity)

theorem Far.cap (hf : Far f s β p b C) (hs : 1 ≤ s) (hC : 0 ≤ C) (J : ℕ)
    (hp : p ≤ β * (2*(J:ℝ)+2)) :
    Cap (remainder logModes J b f) (farConstant J*C) := by
  have hb : 0 < b := by linarith [hf.sep]
  intro r hr hu
  have hlt : |r| < b/2 := by rw [abs_of_pos hr]; linarith [hf.sep]
  have dd := remainder_hasDerivAt logModes hb hf.int hf.ext J
  have h0 := (dd 0 (by decide) hlt).differentiableAt
  have h1 := (dd 1 (by decide) hlt).differentiableAt
  have hbound (j : ℕ) (hj : j ≤ 2) :
      ‖iteratedDeriv j (remainder logModes J b f) r‖ ≤ farConstant J*C := by
    apply (derivative_bound logModes hb hf.int hf.ext J j hj hlt).trans
    rw [abs_of_pos hr]
    have hh := errorConstant_pos J
    unfold farConstant
    apply mul_le_mul _ (hf.moment hs hC J hp) (absoluteMoment_nonneg _ _ _)
      (by have := farConstant_pos J; exact this.le)
    apply mul_le_mul _ _ (by positivity) (add_nonneg (add_nonneg (hh 0).le (hh 1).le) (hh 2).le)
    · have : j = 0 ∨ j = 1 ∨ j = 2 := by omega
      rcases this with rfl | rfl | rfl <;> linarith [hh 0,hh 1,hh 2]
    · exact (pow_le_pow_left₀ hr.le hu.le _).trans (pow_le_pow_right₀ (by norm_num) (Nat.sub_le _ _))
  refine ⟨by simpa using h0,by simpa using h1,by simpa using hbound 0 (by decide),
      by simpa using hbound 1 (by decide),?_⟩
  simpa only [show 2 = 1+1 from rfl, iteratedDeriv_succ,iteratedDeriv_zero] using hbound 2 (by decide)

theorem far_depth {β : ℝ} (hb : 0 < β) (p : ℝ) :
    ∃ J : ℕ, ∀ n ≥ J, p ≤ β * (2*(n:ℝ)+2) := by
  obtain ⟨J,hJ⟩ := exists_nat_gt (p/β)
  refine ⟨J,fun n hn => ?_⟩
  rw [← div_le_iff₀' hb]
  have hn' : (J:ℝ) ≤ n := by exact_mod_cast hn
  linarith

#print axioms Far.moment
#print axioms Far.cap
#print axioms far_depth
end HBL.V7.Item45
