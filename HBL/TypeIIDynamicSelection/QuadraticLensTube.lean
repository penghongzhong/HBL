import HBL.TypeIIDynamicSelection.QuadraticPhysicalError

noncomputable section
open Set Filter MeasureTheory
open scoped Topology InnerProductSpace ENNReal
namespace HBL.TypeIIDynamicSelection.QuadraticLensTube
open HBL.TypeIIDynamicSelection.TerminalMassRigidity HBL.TypeIIDynamicSelection.QuadraticTypeII
open HBL.TypeIIDynamicSelection.QuadraticCriticalDilation HBL.TypeIIDynamicSelection.QuadraticLensDynamics
open HBL.TypeIIDynamicSelection.QuadraticTrapCoercivity HBL.TypeIIDynamicSelection.QuadraticWeakTube
open HBL.TypeIIDynamicSelection.QuadraticQuarticDerivative HBL.TypeIIDynamicSelection.QuadraticPhysicalError
private abbrev μ : Measure ℝ := volume.restrict (Ioi 0)

/-- A physical snapshot compared to its approximate snapshot in lens coordinates. -/
def lensDifference (l b : ℝ) (q ref : RayL2) (y : ℝ) : ℂ :=
  phase b y * ((Real.sqrt l : ℂ)⁻¹ * (rayField q (y/l) - rayField ref (y/l)))

theorem phase_cancel (b y : ℝ) : phase (-b) y * phase b y = 1 := by
  unfold phase
  rw [← Complex.exp_add]
  push_cast
  ring_nf
  simp

theorem undo_lens {l b : ℝ} (hl : 0<l) (q ref : RayL2) (r : ℝ) :
    rayField q r - rayField ref r = (Real.sqrt l : ℂ)*phase (-b) (l*r)*lensDifference l b q ref (l*r) := by
  unfold lensDifference
  have h : (l*r)/l=r := by field_simp
  rw [h]
  have inv := phase_cancel b (l*r)
  have ne : (Real.sqrt l:ℂ)≠0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hl).ne'
  field_simp
  linear_combination (-(rayField q r-rayField ref r)) * inv

/-- A finite-time bound of order s^(-5/4) on the reduced energy of the actual
lens difference gives a physical critical-energy error of order s^(-3/8). -/
theorem bootstrap_error (q ref : RayL2) (a d : ℝ) (v : RayL2) {s l B : ℝ}
    (hs : 4≤s) (hl : 0<l) (hB : 0≤B)
    (pos : ∀ᵐ r : ℝ, r≤0 → q r=0) (posRef : ∀ᵐ r : ℝ, r≤0 → ref r=0)
    (decomposition : ∀ r : ℝ, 0<r → lensDifference l (clockB s) q ref r = fullField a d v r)
    (variance : Integrable (trapDensity (fullField a d v)) μ)
    (bootstrap : reducedEnergy (Real.sqrt s) v (fullField a d v) ≤ B^2*s^(-(5/4):ℝ)) :
    ‖q-ref‖ ≤ Real.sqrt errorConstant * B * s^(-(3/8):ℝ) := by
  have sp : 0<s := by linarith
  have h := physical_energy_difference q ref a d v hs hl pos posRef variance (by
    intro r hr
    rw [← decomposition (l*r) (mul_pos hl hr)]
    exact undo_lens hl q ref r)
  have k0 : 0 ≤ errorConstant := by unfold errorConstant; positivity
  have powId : Real.sqrt s*s^(-(5/4):ℝ) = (s^(-(3/8):ℝ))^2 := by
    rw [Real.sqrt_eq_rpow,← Real.rpow_add sp,← Real.rpow_natCast (s^(-(3/8):ℝ)) 2,← Real.rpow_mul sp.le]
    norm_num
  apply le_of_sq_le_sq _ (by positivity)
  apply (h.trans (mul_le_mul_of_nonneg_left bootstrap (by positivity))).trans_eq
  rw [mul_pow,mul_pow,Real.sq_sqrt k0,←powId]
  ring

/-- Both the tube and the uniform physical energy pass from an approximation
with controlled energy remainder to its exact finite-time solution. -/
theorem tube_and_energy {q ref : RayL2} {l δ ε M : ℝ}
    (tube : bubbleTube ref l δ) (energy : ‖ref‖≤M) (error : ‖q-ref‖≤ε) :
    bubbleTube q l (δ+ε) ∧ ‖q‖≤M+ε := by
  obtain ⟨p,z,hp,hz,repr⟩ := tube
  refine ⟨⟨p,z+(q-ref),hp,(norm_add_le _ _).trans (add_le_add hz error),?_⟩,?_⟩
  · intro r hr
    rw [primitive_add,primitive_sub,repr r hr]
    abel
  · calc ‖q‖ = ‖ref + (q-ref)‖ := by rw [add_sub_cancel]
         _ ≤ ‖ref‖+‖q-ref‖ := norm_add_le _ _
         _ ≤ _ := add_le_add energy error

#print axioms bootstrap_error
#print axioms tube_and_energy
end HBL.TypeIIDynamicSelection.QuadraticLensTube
