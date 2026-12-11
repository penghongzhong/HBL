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
end
end HBL.V7.R16