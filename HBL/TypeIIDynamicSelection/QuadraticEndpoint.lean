import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic

noncomputable section
open Set
namespace HBL.TypeIIDynamicSelection.QuadraticTypeII

/-- Squared endpoint weight for the lens energy. -/
def endpointWeight (m x : ℝ) : ℝ := x ^ (-(4/3) : ℝ) * (Real.log x) ^ m

private theorem endpointWeight_hasDerivAt {x : ℝ} (hx : 1 < x) (m : ℝ) :
    HasDerivAt (endpointWeight m)
      (endpointWeight m x / x * (-(4/3) + m / Real.log x)) x := by
  have hx0 : 0 < x := lt_trans zero_lt_one hx
  have hl : 0 < Real.log x := Real.log_pos hx
  have hd := Real.hasDerivAt_rpow_const (p := -(4/3 : ℝ)) (Or.inl hx0.ne')
  have hlog := (Real.hasDerivAt_log hx0.ne').rpow_const (p := m) (Or.inl hl.ne')
  convert hd.mul hlog using 1
  · rfl
  unfold endpointWeight
  rw [Real.rpow_sub_one hx0.ne', Real.rpow_sub_one hl.ne']
  field_simp

/-- Finite-terminal comparison at the power 4/3 with a logarithmic factor.
    There is no positivity assumption on the signed energy H. -/
theorem backward_lens_log_endpoint (H H' : ℝ → ℝ) {s S B K m : ℝ}
    (hs : 1 < s) (hsS : s ≤ S) (hB : 0 ≤ B) (hK : K ≤ B/3)
    (hm : 3*m ≤ Real.log s)
    (hreg : ∀ x ∈ Icc s S, HasDerivAt H (H' x) x)
    (hdiff : ∀ x ∈ Icc s S,
      -(2/3) * H x - K * endpointWeight m x ≤ x * H' x)
    (hterminal : H S ≤ B * endpointWeight m S) :
    H s ≤ B * endpointWeight m s := by
  let a : ℝ := 2/3
  let E := endpointWeight m
  let G := fun x => x^a * (H x - B * E x)
  let G' := fun x => a * x^(a-1) * (H x - B*E x) +
    x^a * (H' x - B*(E x / x * (-(4/3) + m / Real.log x)))
  have hpos (x : ℝ) (hx : x ∈ Icc s S) : 0 < x :=
    (zero_lt_one.trans hs).trans_le hx.1
  have hder (x : ℝ) (hx : x ∈ Icc s S) : HasDerivAt G (G' x) x := by
    have hd := Real.hasDerivAt_rpow_const (p := a) (Or.inl (hpos x hx).ne')
    have hE := endpointWeight_hasDerivAt (hs.trans_le hx.1) m
    convert hd.mul ((hreg x hx).sub (hE.const_mul B)) using 1
  have hsign (x : ℝ) (hx : x ∈ Icc s S) : 0 ≤ G' x := by
    have hx0 := hpos x hx
    have hl := Real.log_pos (hs.trans_le hx.1)
    have hm' : m / Real.log x ≤ 1/3 := by
      apply (div_le_iff₀ hl).2
      linarith [hm.trans (Real.log_le_log (zero_lt_one.trans hs) hx.1)]
    have hE : 0 ≤ E x := mul_nonneg (Real.rpow_nonneg hx0.le _) (Real.rpow_nonneg hl.le _)
    have hsource : K * E x ≤ (2/3-m/Real.log x)*B*E x := by
      apply mul_le_mul_of_nonneg_right _ hE
      nlinarith [mul_nonneg (sub_nonneg.mpr hm') hB]
    have hnonneg : 0 ≤ a*H x + x*H' x + ((2/3-m/Real.log x)*B)*E x := by
      dsimp only [a,E] at *
      linarith [hdiff x hx]
    have hid : x*G' x = x^a *
        (a*H x + x*H' x + ((2/3-m/Real.log x)*B)*E x) := by
      dsimp only [G',a]
      rw [Real.rpow_sub_one hx0.ne']
      field_simp
      ring
    exact nonneg_of_mul_nonneg_right (hid ▸ mul_nonneg (Real.rpow_nonneg hx0.le _) hnonneg) hx0
  have hmon : MonotoneOn G (Icc s S) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc s S)
      (fun x hx => (hder x hx).continuousAt.continuousWithinAt)
      (fun x hx => (hder x (interior_subset hx)).hasDerivWithinAt)
      (fun x hx => hsign x (interior_subset hx))
  have hend : G S ≤ 0 := mul_nonpos_of_nonneg_of_nonpos
    (Real.rpow_nonneg ((zero_lt_one.trans hs).le.trans hsS) a) (sub_nonpos.mpr hterminal)
  have hstart : G s ≤ 0 := (hmon ⟨le_rfl,hsS⟩ ⟨hsS,le_rfl⟩ hsS).trans hend
  exact sub_nonpos.mp (nonpos_of_mul_nonpos_right hstart (Real.rpow_pos_of_pos (zero_lt_one.trans hs) a))

#print axioms backward_lens_log_endpoint
end HBL.TypeIIDynamicSelection.QuadraticTypeII
