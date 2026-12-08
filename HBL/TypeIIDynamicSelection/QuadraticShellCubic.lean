import HBL.TypeIIDynamicSelection.QuadraticPhysicalDensity

/-! Cubic part of the physical complex residual on the matching annulus.
The potential in this multiplication is the potential of the full field. -/
noncomputable section
open HBL.TypeIIDynamicSelection.QuadraticPhysicalDensity
namespace HBL.TypeIIDynamicSelection.QuadraticShellCubic

private structure Bound (r : ℝ) (f : ℝ → ℝ) (C : ℝ) : Prop where
  smooth : DifferentiableAt ℝ f r
  bound : firstOrder f r ≤ C

private theorem Bound.nn {r A : ℝ} {f : ℝ → ℝ} (h : Bound r f A) : 0 ≤ A :=
  (add_nonneg (abs_nonneg _) (abs_nonneg _)).trans h.bound

private theorem Bound.add {f g : ℝ → ℝ} {r A B : ℝ} (hf : Bound r f A) (hg : Bound r g B) :
    Bound r (f+g) (A+B) := by
  refine ⟨hf.smooth.add hg.smooth,?_⟩
  calc
    firstOrder (f+g) r ≤ firstOrder f r + firstOrder g r := by
      simp only [firstOrder,Pi.add_apply,deriv_add hf.smooth hg.smooth,mul_add]
      linarith [abs_add_le (f r) (g r),abs_add_le (r*deriv f r) (r*deriv g r)]
    _ ≤ A+B := add_le_add hf.bound hg.bound

private theorem Bound.mul {f g : ℝ → ℝ} {r A B : ℝ} (hf : Bound r f A) (hg : Bound r g B) :
    Bound r (f*g) (A*B) := by
  refine ⟨hf.smooth.mul hg.smooth,?_⟩
  calc
    firstOrder (f*g) r ≤ firstOrder f r * firstOrder g r := by
      simp only [firstOrder,Pi.mul_apply,deriv_mul hf.smooth hg.smooth,abs_mul]
      have h := abs_add_le (deriv f r*g r) (f r*deriv g r)
      rw [abs_mul,abs_mul] at h
      nlinarith [mul_le_mul_of_nonneg_left h (abs_nonneg r),mul_nonneg (mul_nonneg (abs_nonneg r) (abs_nonneg (deriv f r)))
        (mul_nonneg (abs_nonneg r) (abs_nonneg (deriv g r)))]
    _ ≤ A*B := mul_le_mul hf.bound hg.bound (add_nonneg (abs_nonneg _) (abs_nonneg _)) hf.nn

def cubicRe (P P₀ a b d h : ℝ → ℝ) : ℝ → ℝ :=
  P*a*(a*a+b*b) - P₀*d*(h*h)

def cubicIm (P P₀ a b h : ℝ → ℝ) : ℝ → ℝ :=
  P*b*(a*a+b*b) - P₀*h*(h*h)

private theorem shell_bound_generic (P P₀ a b d h : ℝ → ℝ) {r A B U F J S : ℝ}
    (ha : Bound r a A) (hb : Bound r b B) (hh : Bound r h B)
    (hd : Bound r (a-d) F) (he : Bound r (b-h) U)
    (hP : Bound r (P-P₀) J) (hbase : Bound r P₀ S) :
    firstOrder (cubicRe P P₀ a b d h) r + firstOrder (cubicIm P P₀ a b h) r ≤
      J*(A+B)*(A*A+B*B) +
      S*(A*A*A + F*(B*B) + A*U*(B+B) + B*(A*A) + U*(B*B+B*B+B*B)) := by
  have hr : cubicRe P P₀ a b d h =
      (P-P₀)*a*(a*a+b*b) + P₀*(a*a*a+(a-d)*(h*h)+a*(b-h)*(b+h)) := by
    funext x
    simp only [cubicRe,Pi.add_apply,Pi.sub_apply,Pi.mul_apply]
    ring
  have hi : cubicIm P P₀ a b h =
      (P-P₀)*b*(a*a+b*b) + P₀*(b*(a*a)+(b-h)*(b*b+b*h+h*h)) := by
    funext x
    simp only [cubicIm,Pi.add_apply,Pi.sub_apply,Pi.mul_apply]
    ring
  have hsum := (ha.mul ha).add (hb.mul hb)
  have h1 := ((hP.mul ha).mul hsum).add (hbase.mul
    ((((ha.mul ha).mul ha).add (hd.mul (hh.mul hh))).add ((ha.mul he).mul (hb.add hh))))
  have h2 := ((hP.mul hb).mul hsum).add (hbase.mul
    ((hb.mul (ha.mul ha)).add (he.mul (((hb.mul hb).add (hb.mul hh)).add (hh.mul hh)))))
  rw [hr,hi]
  exact (add_le_add h1.bound h2.bound).trans_eq (by ring)

/-- On tau ≤ r², the retained local terms are precisely the order-zero
imaginary and order-one real cubic terms. Both the value and the Euler
derivative of the rest have scale tau²/r, for the real and imaginary parts. -/
theorem shell_cubic_first_order_bound (P P₀ a b d h : ℝ → ℝ) {r τ C R : ℝ}
    (hr : 0 < r) (ht : 0 ≤ τ) (ht1 : τ ≤ 1) (htr : τ ≤ r^2) (hrR : r ≤ R)
    (hC : 0 ≤ C) (ha : DifferentiableAt ℝ a r) (hb : DifferentiableAt ℝ b r)
    (hh : DifferentiableAt ℝ h r) (hd : DifferentiableAt ℝ d r)
    (hP : DifferentiableAt ℝ P r) (hP₀ : DifferentiableAt ℝ P₀ r)
    (hA : firstOrder a r ≤ C*(τ/r)) (hB : firstOrder b r ≤ C*r)
    (hH : firstOrder h r ≤ C*r)
    (hF : firstOrder (a-d) r ≤ C*(τ^5/r^3))
    (hU : firstOrder (b-h) r ≤ C*(τ^2*r))
    (hJ : firstOrder (P-P₀) r ≤ C*(τ^2*(1+1/r^2))) (hS : firstOrder P₀ r ≤ C) :
    firstOrder (cubicRe P P₀ a b d h) r + firstOrder (cubicIm P P₀ a b h) r ≤
      C^4*(3+6*R^2+7*R^4)*(τ^2/r) := by
  let A := C*(τ/r)
  let B := C*r
  let U := C*(τ^2*r)
  let F := C*(τ^5/r^3)
  let J := C*(τ^2*(1+1/r^2))
  have hab : A ≤ B := mul_le_mul_of_nonneg_left ((div_le_iff₀ hr).2 (by simpa [pow_two] using htr)) hC
  have hB' : 0 ≤ B := mul_nonneg hC hr.le
  have hA' : 0 ≤ A := mul_nonneg hC (div_nonneg ht hr.le)
  have hJ' : 0 ≤ J := by dsimp [J]; positivity
  have hgen := shell_bound_generic P P₀ a b d h
    (show Bound r a A from ⟨ha,hA⟩) (show Bound r b B from ⟨hb,hB⟩)
    (show Bound r h B from ⟨hh,hH⟩) (show Bound r (a-d) F from ⟨ha.sub hd,hF⟩)
    (show Bound r (b-h) U from ⟨hb.sub hh,hU⟩) (show Bound r (P-P₀) J from ⟨hP.sub hP₀,hJ⟩)
    (show Bound r P₀ C from ⟨hP₀,hS⟩)
  have hswap : J*(A+B)*(A*A+B*B) ≤ J*(B+B)*(B*B+B*B) :=
    mul_le_mul (mul_le_mul_of_nonneg_left (add_le_add hab le_rfl) hJ')
      (add_le_add (mul_le_mul hab hab hA' hB') le_rfl)
      (add_nonneg (mul_nonneg hA' hA') (mul_nonneg hB' hB'))
      (mul_nonneg hJ' (add_nonneg hB' hB'))
  have hr2 := pow_le_pow_left₀ hr.le hrR 2
  have hr4 := pow_le_pow_left₀ hr.le hrR 4
  have htr' : τ/r^2 ≤ 1 := (div_le_iff₀ (sq_pos_of_pos hr)).2 (by simpa using htr)
  have ht3 : τ^3 ≤ 1 := by simpa using pow_le_pow_left₀ ht ht1 3
  calc
    _ ≤ _ := hgen
    _ ≤ J*(B+B)*(B*B+B*B) +
      C*(A*A*A + F*(B*B) + A*U*(B+B) + B*(A*A) + U*(B*B+B*B+B*B)) := add_le_add hswap le_rfl
    _ = (C^4*(τ^2/r))*(4*(r^4+r^2)+τ/r^2+τ^3+2*τ*r^2+1+3*r^4) := by
      dsimp only [J,B,A,F,U]
      field_simp
      ring
    _ ≤ (C^4*(τ^2/r))*(3+6*R^2+7*R^4) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      nlinarith [mul_nonneg (sub_nonneg.mpr ht1) (sq_nonneg r)]
    _ = _ := by ring

#print axioms shell_cubic_first_order_bound
end HBL.TypeIIDynamicSelection.QuadraticShellCubic
