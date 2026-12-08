import HBL.TypeIIDynamicSelection.QuadraticLensTube
import HBL.TypeIIDynamicSelection.QuadraticBubbleCoordinate
import HBL.TypeIIDynamicSelection.QuadraticRadiationCoordinate
import HBL.TypeIIDynamicSelection.QuadraticReferenceGradient

/-! Critical norm and fixed probe tube for a physical solution snapshot
compared to the matched approximate field through its lens perturbation. -/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology InnerProductSpace ENNReal
namespace HBL.TypeIIDynamicSelection.QuadraticFiniteTube
open HBL.TypeIIDynamicSelection.TerminalMassRigidity HBL.TypeIIDynamicSelection.QuadraticTypeII
open HBL.TypeIIDynamicSelection.QuadraticCriticalDilation HBL.TypeIIDynamicSelection.QuadraticLensDynamics
open HBL.TypeIIDynamicSelection.QuadraticTrapCoercivity HBL.TypeIIDynamicSelection.QuadraticWeakTube
open HBL.TypeIIDynamicSelection.QuadraticQuarticDerivative HBL.TypeIIDynamicSelection.QuadraticPhysicalError
open HBL.TypeIIDynamicSelection.QuadraticLensTube HBL.TypeIIDynamicSelection.QuadraticBubbleCoordinate
open HBL.TypeIIDynamicSelection.QuadraticRadiationCoordinate HBL.TypeIIDynamicSelection.QuadraticTerminalRadiation
open HBL.TypeIIDynamicSelection.QuadraticReferenceGradient
private abbrev μ : Measure ℝ := volume.restrict (Ioi 0)

/-- The full approximate field after subtracting the scaled bubble and the
actual compact terminal radiation ih. -/
def profileError (ref : RayL2) (l δ d r : ℝ) : ℂ :=
  rayField ref r - ((Real.sqrt l * HBL.Modulation.bubble (l*r):ℝ):ℂ) -
    Complex.I * (radiation δ d r:ℂ)

theorem reference_estimate (ref : RayL2) {δ l d η : ℝ}
    (hl : 0<l) (hd : 0<δ) (hs : δ≤1) (hD : |d|≤1) (hη : 0≤η)
    (pos : ∀ᵐ r : ℝ, r≤0 → ref r=0)
    (diff : ∀ r : ℝ, 0<r → DifferentiableAt ℝ (profileError ref l δ d) r)
    (finite : IntegrableOn (fun r => (r*‖deriv (profileError ref l δ d) r‖)^2) (Ioi 0))
    (origin : ContinuousWithinAt (fun r : ℝ => r*‖profileError ref l δ d r‖^2) (Ici 0) 0)
    (far : Tendsto (fun r : ℝ => r*‖profileError ref l δ d r‖^2) atTop (𝓝 0))
    (gradient : (∫ r in Ioi (0:ℝ), (r*‖deriv (profileError ref l δ d) r‖)^2) ≤ η^2) :
    let ε := radiationConstant*(δ*Real.sqrt δ)+η
    bubbleTube ref l ε ∧ ‖ref‖ ≤ Real.sqrt Real.pi+ε := by
  let h := radiationCoordinate hd d
  let W := ground hl
  let R := ref-(W+Complex.I • h)
  have posR : ∀ᵐ r : ℝ, r≤0 → R r=0 := by
    filter_upwards [pos,ground_positive hl,radiation_positive hd d,
      Lp.coeFn_sub ref (W+Complex.I • h),Lp.coeFn_add W (Complex.I • h),Lp.coeFn_smul Complex.I h]
      with r hp hw hh h1 h2 h3 hr
    change (ref-(W+Complex.I • h)) r=0
    simp only [h1,Pi.sub_apply,h2,Pi.add_apply,h3,Pi.smul_apply,hp hr,
      show W r=0 from hw hr,show h r=0 from hh hr,smul_zero,add_zero,sub_self]
  have rep (r : ℝ) (hr : 0<r) : energyPrimitive R r = (r:ℂ)*profileError ref l δ d r := by
    rw [show R=ref-(W+Complex.I • h) by rfl,primitive_sub,primitive_add,primitive_complex_smul,
      show energyPrimitive W r = (bubbleMassField l r:ℂ) from ground_primitive hl hr,
      show energyPrimitive h r = ((r*radiation δ d r:ℝ):ℂ) from radiation_primitive hd d hr]
    have rr : (r:ℂ) * rayField ref r = energyPrimitive ref r := by
      unfold rayField
      field_simp [Complex.ofReal_ne_zero.mpr hr.ne']
    unfold profileError bubbleMassField
    push_cast
    linear_combination -rr
  have hR : ‖R‖≤η := le_of_sq_le_sq ((radial_gradient_identity posR rep diff finite origin far).le.trans gradient) hη
  have hH : ‖Complex.I • h‖ ≤ radiationConstant*(δ*Real.sqrt δ) := by
    rw [norm_smul,Complex.norm_I,one_mul]
    exact radiation_bound hd hs hD
  have eB := (norm_add_le (Complex.I • h) R).trans (add_le_add hH hR)
  have av : ref = W+(Complex.I • h+R) := by dsimp only [R]; abel
  refine ⟨⟨1,Complex.I • h+R,norm_one,eB,?_⟩,?_⟩
  · intro r hr
    conv_lhs => rw [av,primitive_add]
    rw [one_mul]
    congr 1
    exact ground_primitive hl hr
  · calc ‖ref‖ = ‖W+(Complex.I • h+R)‖ := congrArg norm av
         _ ≤ ‖W‖+‖Complex.I • h+R‖ := norm_add_le _ _
         _ ≤ _ := add_le_add (ground_bound hl) eB

/-- Coercivity bootstrap and reference-field gradient control imply the
project's fixed 1/8 probe tube and an explicit uniform physical energy. -/
theorem finite_tube_energy (q ref : RayL2) (a c : ℝ) (v : RayL2) {s l B δ d η : ℝ}
    (hs : 4≤s) (hl : 0<l) (hB : 0≤B) (hd : 0<δ) (hsδ : δ≤1) (hD : |d|≤1) (hη : 0≤η)
    (pos : ∀ᵐ r : ℝ, r≤0 → q r=0) (posRef : ∀ᵐ r : ℝ, r≤0 → ref r=0)
    (decomposition : ∀ r : ℝ, 0<r → lensDifference l (clockB s) q ref r = fullField a c v r)
    (variance : Integrable (trapDensity (fullField a c v)) μ)
    (bootstrap : reducedEnergy (Real.sqrt s) v (fullField a c v) ≤ B^2*s^(-(5/4):ℝ))
    (diff : ∀ r : ℝ, 0<r → DifferentiableAt ℝ (profileError ref l δ d) r)
    (finite : IntegrableOn (fun r => (r*‖deriv (profileError ref l δ d) r‖)^2) (Ioi 0))
    (origin : ContinuousWithinAt (fun r : ℝ => r*‖profileError ref l δ d r‖^2) (Ici 0) 0)
    (far : Tendsto (fun r : ℝ => r*‖profileError ref l δ d r‖^2) atTop (𝓝 0))
    (gradient : (∫ r in Ioi (0:ℝ), (r*‖deriv (profileError ref l δ d) r‖)^2) ≤ η^2)
    (size : radiationConstant*(δ*Real.sqrt δ)+η+Real.sqrt errorConstant*B*s^(-(3/8):ℝ) ≤ 1/8) :
    bubbleTube q l (1/8) ∧ ‖q‖≤Real.sqrt Real.pi+1/8 := by
  obtain ⟨tube,energy⟩ := reference_estimate ref hl hd hsδ hD hη posRef diff finite origin far gradient
  have closeness := bootstrap_error q ref a c v hs hl hB pos posRef decomposition variance bootstrap
  obtain ⟨⟨p,e,hp,he,repr⟩,en⟩ := tube_and_energy tube energy closeness
  exact ⟨⟨p,e,hp,he.trans size,repr⟩,by linarith⟩

#print axioms reference_estimate
#print axioms finite_tube_energy
end HBL.TypeIIDynamicSelection.QuadraticFiniteTube
