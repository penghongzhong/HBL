module
public import HBL.V7.Original31Volterra

/-! Recover the physical clock and the signs of the real-linear Duhamel formula. -/
@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace HBL.V7.Item31.Frame
variable {D E : Type*}
  [NormedAddCommGroup D] [NormedSpace ℝ D] [CompleteSpace D]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  {T : ℝ} {a M : ℝ} {F : ℝ → D} (H : Frame D E T)
  (J : D →ₗᵢ[ℝ] D)

omit [CompleteSpace D] in
theorem rotate (h : Source (fun r => F (T-r)) T a M) :
    Source (fun r => J (F (T-r))) T a M := by
  refine ⟨h.pos,h.size,J.continuous.comp_continuousOn h.cont,?_⟩
  intro r hr
  rw [J.norm_map]
  exact h.bound r hr

def physical (F : ℝ → D) (t : ℝ) :=
  H.solution (fun r => J (F (T-r))) (T-t)

theorem duhamel (h : Source (fun r => F (T-r)) T a M) {t : ℝ} (ht : t ∈ Ico 0 T) :
    H.physical J F t =
      ∫ s in t..T, H.propagate (T-t) (T-s) (J (F s)) := by
  have hr : T-t ∈ Ioc 0 T := ⟨sub_pos.mpr ht.2, sub_le_self _ ht.1⟩
  unfold physical
  rw [H.formula (rotate J h) hr]
  have e := intervalIntegral.integral_comp_sub_left (a := t) (b := T)
    (fun r => H.propagate (T-t) r (J (F (T-r)))) T
  simpa only [sub_sub_cancel,sub_self] using e.symm

/-- I is multiplication by the imaginary unit in the weak space, J the
corresponding isometry in the strong space and L the physical generator. -/
theorem physical_equation (I : E →L[ℝ] E) (L : ℝ → D →L[ℝ] E)
    (hi : ∀ x, I (I x) = -x)
    (hj : ∀ x, H.j (J x) = I (H.j x))
    (hA : ∀ t ∈ Ioo 0 T, ∀ x, H.A (T-t) x = - I (L t x))
    (h : Source (fun r => F (T-r)) T a M) {t : ℝ} (ht : t ∈ Ioo 0 T) :
    I (deriv (fun s => H.j (H.physical J F s)) t) + L t (H.physical J F t) = H.j (F t) := by
  have hr : T-t ∈ Ioo 0 T := ⟨sub_pos.mpr ht.2, sub_lt_self _ ht.1⟩
  have h₁ := (H.deriv_solution (rotate J h) hr).scomp t ((hasDerivAt_id' t).const_sub T)
  have h₂ : HasDerivAt (fun s => H.j (H.physical J F s))
      (-(-I (L t (H.physical J F t)) + I (H.j (F t)))) t := by
    simpa only [Function.comp_def,physical,neg_smul,one_smul,hA t ht,sub_sub_cancel,hj]
      using h₁
  rw [h₂.deriv,map_neg,map_add,map_neg,hi,hi]
  simp only [neg_neg,neg_add_rev,neg_add_cancel_right]

#print axioms rotate
#print axioms duhamel
#print axioms physical_equation
end HBL.V7.Item31.Frame

