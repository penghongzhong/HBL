import Mathlib

/-! Exact radial spherical mode ratios and the quantitative one-negative-mode
coercivity argument used by the Hartree frozen linearization. The conformal
map, integral eigenvalue formula and PDE estimates are proved on paper, not
by these scalar certificates. -/
noncomputable section
namespace HBL.V7.R18

def weight (n : ℕ) : ℝ := 4*(n:ℝ)*((n:ℝ)+2)+3
def plus (n : ℕ) : ℝ := 4*(n:ℝ)*((n:ℝ)+2)-6-12/((n:ℝ)+1)
def minus (n : ℕ) : ℝ := 4*(n:ℝ)*((n:ℝ)+2)

theorem low_modes : plus 0 = -18 ∧ plus 1 = 0 ∧ minus 0 = 0 := by
  norm_num [plus, minus]

theorem plus_sharp_gap (n : ℕ) (hn : 2 ≤ n) :
    (22/35 : ℝ)*weight n ≤ plus n := by
  have h : (2:ℝ) ≤ (n:ℝ) := by exact_mod_cast hn
  have hp : (0:ℝ) < (n:ℝ)+1 := by positivity
  have hdiv : (12:ℝ)/((n:ℝ)+1) ≤ 4 := by
    apply (div_le_iff₀ hp).2
    linarith
  have hmul : 0 ≤ ((n:ℝ)-2)*((n:ℝ)+4) := mul_nonneg (sub_nonneg.mpr h) (by positivity)
  unfold weight plus
  nlinarith only [hdiv,hmul]

theorem plus_gap_attained : plus 2 = (22/35:ℝ)*weight 2 := by
  norm_num [plus,weight]

theorem minus_sharp_gap (n : ℕ) (hn : 1 ≤ n) :
    (4/5:ℝ)*weight n ≤ minus n := by
  have h : (1:ℝ) ≤ (n:ℝ) := by exact_mod_cast hn
  have hp : 0 ≤ ((n:ℝ)-1)*((n:ℝ)+3) := mul_nonneg (sub_nonneg.mpr h) (by positivity)
  unfold weight minus
  nlinarith only [hp]

theorem minus_gap_attained : minus 1 = (4/5:ℝ)*weight 1 := by
  norm_num [minus,weight]

/-- The negative direction has been normalized in the gradient metric.
`p` is the positive part of the form, and `A` is the square of the
negative coordinate. The estimate uses a strict angle to a negative vector. -/
theorem negative_angle (A p h ρ : ℝ)
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hp : (22/35:ℝ)*h ≤ p)
    (hc : 6*A ≤ ρ*p) :
    ((1-ρ)/(ρ/6+35/22))*(A+h) ≤ p-6*A := by
  have hd : 0 < ρ/6+35/22 := by linarith
  have hsum : A+h ≤ (ρ/6+35/22)*p := by
    linarith only [hp,hc]
  have hmul := mul_le_mul_of_nonneg_left hsum (sub_nonneg.mpr hρ1.le)
  rw [div_mul_eq_mul_div]
  apply (div_le_iff₀ hd).2
  have hlow : (1-ρ)*p ≤ p-6*A := by linarith only [hc]
  exact hmul.trans (by
    have ht := mul_le_mul_of_nonneg_right hlow hd.le
    nlinarith only [ht])

/-- All high frequency and physical return margins of R14, as exact
rational inequalities. The frequency threshold is M=s^(1/64). -/
theorem frequency_margins :
    let m₁ : ℝ := 33/32
    let ε : ℝ := 1/64
    let m₂ := m₁-ε/2
    let a := m₁-1/4
    let β : ℝ := 2/3
    (m₂ = 131/128) ∧ (a = 25/32) ∧
    (2*m₁-ε = 2*m₂) ∧
    (2*m₂ > 1+m₁) ∧
    (1+m₁-m₂ > 1) ∧
    (ε*(128-1/2)+a > 1+m₁) ∧
    (2*m₂>2*β) ∧ (a-β=11/96) ∧
    (25/12 > 1+m₁) := by
  norm_num

/-- Resolvent identity without a commutativity assumption. -/
theorem resolvent_difference {R : Type*} [Ring R]
    (X Y TX TY : R) (hX : TX*X = 1) (hY : Y*TY = 1) :
    TX-TY = TX*(Y-X)*TY := by
  calc
    TX-TY = TX*(Y*TY)-(TX*X)*TY := by rw [hX,hY,mul_one,one_mul]
    _ = _ := by noncomm_ring

/-- A pointwise high-frequency comparison in the gradient space:
the perturbed resolvent filter is close to the free filter. -/
theorem square_comparison (a b d : ℝ) (hab : b ≤ a+d)
    (hb : 0 ≤ b) : b^2/2 - d^2 ≤ a^2 := by
  have hs := pow_le_pow_left₀ hb hab 2
  nlinarith only [hs,sq_nonneg (a-d)]

#print axioms resolvent_difference
#print axioms square_comparison
#print axioms low_modes
#print axioms plus_sharp_gap
#print axioms plus_gap_attained
#print axioms minus_sharp_gap
#print axioms minus_gap_attained
#print axioms negative_angle
#print axioms frequency_margins
end HBL.V7.R18