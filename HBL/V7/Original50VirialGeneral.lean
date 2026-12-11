import Mathlib.Tactic

/-! Exact rational Bernstein certificate for one specific localized
Hartree virial discriminant. This is a polynomial statement, not the
full PDE energy identity. -/

namespace HBL.V7.R16

noncomputable section
def e (β t : ℝ) : ℝ := 3/2 + 2*β*t^2*(4*t-3)
def j (β t : ℝ) : ℝ := 3/2 + (4*β-2)*t
def p (β t : ℝ) : ℝ :=
  β*(2*β-5/2-(4*β-2)*t) - 11/18*(4*t-2)
def disc (β t : ℝ) : ℝ :=
  4*(11/36)*e β t*j β t - t^2*(p β t)^2

private def b0 (t : ℝ) : ℝ := (1-t)^4
private def b1 (t : ℝ) : ℝ := 4*t*(1-t)^3
private def b2 (t : ℝ) : ℝ := 6*t^2*(1-t)^2
private def b3 (t : ℝ) : ℝ := 4*t^3*(1-t)
private def b4 (t : ℝ) : ℝ := t^4

private def certShift (t z : ℝ) : ℝ :=
    b0 t * ((2665/1296) * b0 z + (2665/1296) * b1 z + (2665/1296) * b2 z + (2665/1296) * b3 z + (2665/1296) * b4 z)
  + b1 t * ((2665/1296) * b0 z + (5627/2592) * b1 z + (1481/648) * b2 z + (6221/2592) * b3 z + (3259/1296) * b4 z)
  + b2 t * ((8573/7776) * b0 z + (38009/31104) * b1 z + (83221/62208) * b2 z + (45137/31104) * b3 z + (12137/7776) * b4 z)
  + b3 t * ((1387/864) * b0 z + (5569/3456) * b1 z + (10783/6912) * b2 z + (10085/6912) * b3 z + (143/108) * b4 z)
  + b4 t * ((217/576) * b1 z + (2447/3456) * b2 z + (275/288) * b3 z + (17/16) * b4 z)

set_option maxHeartbeats 1500000 in
private theorem shift_identity (t z : ℝ) :
    disc (1/2+z/4) t - 899/1296 = certShift t z := by
  unfold disc e j p certShift b0 b1 b2 b3 b4
  ring

private theorem shift_nonneg (t z : ℝ)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hz0 : 0 ≤ z) (hz1 : z ≤ 1) :
    0 ≤ certShift t z := by
  have ht : 0 ≤ 1-t := by linarith
  have hz : 0 ≤ 1-z := by linarith
  unfold certShift b0 b1 b2 b3 b4
  positivity

/-- The determinant controlling the radial localized Hartree virial
is uniformly separated from zero over ν>1 and all cutoff radii. -/
theorem uniform_det (β t : ℝ)
    (hβ0 : 1/2 ≤ β) (hβ1 : β ≤ 3/4)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    899/1296 ≤ disc β t := by
  let z : ℝ := 4*β-2
  have hz0 : 0 ≤ z := by dsimp [z]; linarith
  have hz1 : z ≤ 1 := by dsimp [z]; linarith
  have hn := shift_nonneg t z ht0 ht1 hz0 hz1
  have hβ : 1/2+z/4 = β := by dsimp [z]; ring
  have hi := shift_identity t z
  rw [hβ] at hi
  linarith

#print axioms uniform_det
private theorem e_lower (β t : ℝ)
    (hβ0 : 1/2 ≤ β) (hβ1 : β ≤ 3/4) (ht0 : 0 ≤ t) :
    9/8 ≤ e β t := by
  have hβ : 0 ≤ β := by linarith
  have hq : 0 ≤ (t-1/2)^2*(4*t+1) := by positivity
  have hsum : 0 ≤ t^2*(4*t-3)+1/4 := by nlinarith [hq]
  have hp := mul_nonneg (show (0:ℝ) ≤ 2*β by positivity) hsum
  unfold e
  nlinarith [hp]

private theorem e_upper (β t : ℝ)
    (hβ0 : 1/2 ≤ β) (hβ1 : β ≤ 3/4)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) : e β t ≤ 3 := by
  have hβ : 0 ≤ β := by linarith
  have hp : 0 ≤ (1-t)*(4*t^2+t+1) := by positivity
  have hq : t^2*(4*t-3) ≤ 1 := by nlinarith [hp]
  have hz := mul_le_mul_of_nonneg_left hq (show 0 ≤ 2*β by positivity)
  unfold e
  linarith

private theorem j_upper (β t : ℝ)
    (hβ0 : 1/2 ≤ β) (hβ1 : β ≤ 3/4)
    (_ht0 : 0 ≤ t) (ht1 : t ≤ 1) : j β t ≤ 5/2 := by
  have hz0 : 0 ≤ 4*β-2 := by linarith
  have hz1 : 4*β-2 ≤ 1 := by linarith
  have hu := mul_le_mul_of_nonneg_left ht1 hz0
  unfold j
  linarith

private theorem trace_upper (β t : ℝ)
    (hβ0 : 1/2 ≤ β) (hβ1 : β ≤ 3/4)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    e β t + (11/36)*j β t ≤ 271/72 := by
  have he := e_upper β t hβ0 hβ1 ht0 ht1
  have hj := j_upper β t hβ0 hβ1 ht0 ht1
  have hm := mul_le_mul_of_nonneg_left hj
    (by norm_num : (0:ℝ) ≤ 11/36)
  linarith

private theorem det_shift (β t : ℝ)
    (hβ0 : 1/2 ≤ β) (hβ1 : β ≤ 3/4)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (t*p β t)^2 ≤
      4*(e β t-1/24)*((11/36)*j β t-1/24) := by
  have hD := uniform_det β t hβ0 hβ1 ht0 ht1
  have htr := trace_upper β t hβ0 hβ1 ht0 ht1
  have hdet : 0 ≤ disc β t -1/6*(e β t+(11/36)*j β t)+1/144 := by
    linarith
  have hident : 4*(e β t-1/24)*((11/36)*j β t-1/24)-(t*p β t)^2 =
      disc β t -1/6*(e β t+(11/36)*j β t)+1/144 := by
    unfold disc
    ring
  linarith

private theorem square_bound (e j p c x y : ℝ) (he : c < e)
    (hd : p^2 ≤ 4*(e-c)*(j-c)) :
    c*(x^2+y^2) ≤ e*x^2+j*y^2-p*x*y := by
  apply le_of_mul_le_mul_left _ (sub_pos.mpr he)
  linarith only [sq_nonneg (2*(e-c)*x-p*y),
    mul_le_mul_of_nonneg_right hd (sq_nonneg y)]

/-- The complete R15 virial quadratic form is coercive for all ν>1. -/
theorem uniform_coercivity (β t x y : ℝ)
    (hβ0 : 1/2 ≤ β) (hβ1 : β ≤ 3/4)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    1/24*(x^2+y^2) ≤
      e β t*x^2+(11/36)*j β t*y^2-t*p β t*x*y := by
  have he := e_lower β t hβ0 hβ1 ht0
  exact square_bound (e β t) ((11/36)*j β t) (t*p β t) (1/24) x y
    (by linarith) (det_shift β t hβ0 hβ1 ht0 ht1)

#print axioms uniform_coercivity


end
end HBL.V7.R16