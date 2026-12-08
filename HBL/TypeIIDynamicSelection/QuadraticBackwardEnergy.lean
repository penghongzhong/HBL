import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic

open Set
noncomputable section
namespace HBL.TypeIIDynamicSelection.QuadraticTypeII

/-- Backward comparison used for the squared lens energy. The energy H is
allowed to change sign. All constants are independent of the terminal time. -/
theorem backward_lens_energy_bound (H H' : ℝ → ℝ) {s S K B : ℝ}
    (hs : 0 < s) (hsS : s ≤ S) (hK : K ≤ (5/4 - 2/3) * B)
    (hreg : ∀ x ∈ Icc s S, HasDerivAt H (H' x) x)
    (hdiff : ∀ x ∈ Icc s S,
      -(2/3) * H x - K * x ^ (-(5/4) : ℝ) ≤ x * H' x)
    (hterminal : H S ≤ B * S ^ (-(5/4) : ℝ)) :
    H s ≤ B * s ^ (-(5/4) : ℝ) := by
  let a : ℝ := 2/3
  let d : ℝ := 5/4
  let G : ℝ → ℝ := fun x => x ^ a * (H x - B * x ^ (-d))
  let G' : ℝ → ℝ := fun x => a * x ^ (a-1) * (H x - B*x^(-d)) +
    x^a * (H' x - B * (-d * x^(-d-1)))
  have hg (x : ℝ) (hx : x ∈ Icc s S) : HasDerivAt G (G' x) x := by
    have hpos : 0 < x := hs.trans_le hx.1
    have ha := Real.hasDerivAt_rpow_const (p := a) (Or.inl hpos.ne')
    have hb := Real.hasDerivAt_rpow_const (p := -d) (Or.inl hpos.ne')
    convert ha.mul ((hreg x hx).sub (hb.const_mul B)) using 1
  have hsign (x : ℝ) (hx : x ∈ Icc s S) : 0 ≤ G' x := by
    have hpos : 0 < x := hs.trans_le hx.1
    have Hx : 0 ≤ a * H x + x * H' x + (d-a)*B*x^(-d) := by
      have hsource := mul_le_mul_of_nonneg_right hK (Real.rpow_nonneg hpos.le (-d))
      dsimp [a,d] at *
      linarith [hdiff x hx]
    have hid : x * G' x = x^a * (a*H x + x*H' x + (d-a)*B*x^(-d)) := by
      dsimp only [G']
      rw [Real.rpow_sub_one hpos.ne', Real.rpow_sub_one hpos.ne']
      field_simp
      ring
    have hh : 0 ≤ x * G' x := hid ▸ mul_nonneg (Real.rpow_nonneg hpos.le _) Hx
    exact nonneg_of_mul_nonneg_right hh hpos
  have hmon : MonotoneOn G (Icc s S) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc s S)
      (fun x hx => (hg x hx).continuousAt.continuousWithinAt)
      (fun x hx => (hg x (interior_subset hx)).hasDerivWithinAt)
      (fun x hx => hsign x (interior_subset hx))
  have hend : G S ≤ 0 := mul_nonpos_of_nonneg_of_nonpos
    (Real.rpow_nonneg (hs.le.trans hsS) a) (sub_nonpos.mpr hterminal)
  have hstart : G s ≤ 0 := (hmon ⟨le_rfl,hsS⟩ ⟨hsS,le_rfl⟩ hsS).trans hend
  exact sub_nonpos.mp (nonpos_of_mul_nonpos_right hstart (Real.rpow_pos_of_pos hs a))

/-- Keep the genuine forcing at its own exponent. After multiplication by
time it decays as s^(-61/48), while the squared bootstrap has power -5/4.
The forcing gain and its coefficient are uniform in the terminal time. -/
theorem backward_lens_energy_with_forcing (H H' : ℝ → ℝ) {s S K B C : ℝ}
    (hs : 0 < s) (hsS : s ≤ S) (hC : 0 ≤ C) (hK : K ≤ (7/12)*B)
    (hreg : ∀ x ∈ Icc s S, HasDerivAt H (H' x) x)
    (hdiff : ∀ x ∈ Icc s S, -(2/3)*H x - K*x^(-(5/4):ℝ)
      - C*x^(-(61/48):ℝ) ≤ x*H' x)
    (hterminal : H S ≤ B*S^(-(5/4):ℝ)) :
    H s ≤ B*s^(-(5/4):ℝ) + (48/29)*C*s^(-(61/48):ℝ) := by
  let p : ℝ := -(61/48)
  let c : ℝ := (48/29)*C
  let J (x : ℝ) := H x - c*x^p
  let J' (x : ℝ) := H' x - c*(p*x^(p-1))
  have hJ (x : ℝ) (hx : x ∈ Icc s S) : HasDerivAt J (J' x) x := by
    have hxpos := hs.trans_le hx.1
    exact (hreg x hx).sub ((Real.hasDerivAt_rpow_const (p := p) (Or.inl hxpos.ne')).const_mul c)
  have hdJ (x : ℝ) (hx : x ∈ Icc s S) :
      -(2/3)*J x - K*x^(-(5/4):ℝ) ≤ x*J' x := by
    have hxpos := hs.trans_le hx.1
    have hquot : x*(c*(p*x^(p-1))) = c*p*x^p := by
      rw [Real.rpow_sub_one hxpos.ne']
      field_simp
    dsimp only [J, J']
    rw [mul_sub x, hquot]
    have hx' := hdiff x hx
    dsimp [p,c]
    linarith
  have htermJ : J S ≤ B*S^(-(5/4):ℝ) := by
    have hnn : 0 ≤ c*S^p := mul_nonneg (by dsimp [c]; positivity) (Real.rpow_nonneg (hs.le.trans hsS) _)
    dsimp only [J]
    linarith
  have h := backward_lens_energy_bound J J' hs hsS (by linarith) hJ hdJ htermJ
  dsimp [J,c,p] at h
  linarith

#print axioms backward_lens_energy_bound
#print axioms backward_lens_energy_with_forcing
end HBL.TypeIIDynamicSelection.QuadraticTypeII
