import HBL.TypeIIDynamicSelection.DynamicMassRadius
import Mathlib.Analysis.Calculus.FDeriv.OfCompLeft
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
open Filter Set
open scoped Topology
noncomputable section
namespace HBL.TypeIIDynamicSelection.DynamicMassRadius

/-- Any continuous branch on a regular level of a differentiable planar
function is differentiable when the derivative in the second variable is
nonzero. No new branch is constructed or chosen. -/
theorem differentiableAt_of_regular_level {G : ℝ × ℝ → ℝ} {ρ : ℝ → ℝ} {t b : ℝ}
    {L : (ℝ × ℝ) →L[ℝ] ℝ} (hG : HasFDerivAt G L (t,ρ t))
    (hρ : ContinuousAt ρ t) (hlevel : ∀ᶠ s in 𝓝 t, G (s,ρ s) = b)
    (hL : L (0,1) ≠ 0) : DifferentiableAt ℝ ρ t := by
  let P := ContinuousLinearMap.fst ℝ ℝ ℝ
  let S := ContinuousLinearMap.snd ℝ ℝ ℝ
  let B := P.prod ((L (0,1))⁻¹ • (S - L (1,0) • P))
  have elem (x y : ℝ) : L (x,y) = x * L (1,0) + y * L (0,1) := by
    have h : (x,y) = x • ((1,0):ℝ × ℝ) + y • ((0,1):ℝ × ℝ) := by simp
    rw [h, map_add, map_smul, map_smul]
    rfl
  have left : Function.LeftInverse B (P.prod L) := by
    rintro ⟨x,y⟩
    apply Prod.ext
    · rfl
    · change (L (0,1))⁻¹ * (L (x,y) - L (1,0) * x) = y
      rw [elem x y]
      field_simp [hL]
      ring
  let f := fun p : ℝ × ℝ => (p.1,G p)
  let g := fun s : ℝ => (s,ρ s)
  let h := fun s : ℝ => (s,b)
  have cf : HasFDerivAt f (P.prod L) (g t) := hasFDerivAt_fst.prodMk hG
  have cg : ContinuousAt g t := continuousAt_id.prodMk hρ
  have dh := (hasFDerivAt_id (𝕜:=ℝ) t).prodMk (hasFDerivAt_const (𝕜:=ℝ) b t)
  have eq : f ∘ g =ᶠ[𝓝 t] h := hlevel.mono (fun s hs => Prod.ext rfl hs)
  have dg := HasFDerivAt.of_comp_of_leftInverse cg cf dh eq left
  exact dg.snd.differentiableAt

/-- A continuous physical mass radius is automatically differentiable at
every transverse point of its mass level. -/
theorem mass_radius_differentiableAt {F : ℝ → ℝ → ℂ} {ρ : ℝ → ℝ} {K t : ℝ}
    (hF : Continuous (F t))
    (hM : DifferentiableAt ℝ (fun p : ℝ × ℝ => massInside F p.1 p.2) (t,ρ t))
    (hρ : ContinuousAt ρ t)
    (hlevel : ∀ᶠ s in 𝓝 t, massInside F s (ρ s) = K*(ρ s)^2)
    (hn : transverse K F t (ρ t) ≠ 0) :
    DifferentiableAt ℝ ρ t := by
  let G := fun p : ℝ × ℝ => massInside F p.1 p.2 - K*p.2^2
  have hg : DifferentiableAt ℝ G (t,ρ t) :=
    hM.sub ((differentiableAt_snd.pow 2).const_mul K)
  let L := fderiv ℝ G (t,ρ t)
  have hd : HasFDerivAt G L (t,ρ t) := hg.hasFDerivAt
  have hL : HasDerivAt (fun r => massInside F t r - K*r^2) (L (0,1)) (ρ t) :=
    hd.comp_hasDerivAt (f:=fun r : ℝ => (t,r)) (ρ t)
      ((hasDerivAt_const (ρ t) t).prodMk (hasDerivAt_id (ρ t)))
  have h := hL.unique ((radial_mass_derivative hF).sub
    (((hasDerivAt_id (ρ t)).pow 2).const_mul K))
  apply differentiableAt_of_regular_level hd hρ (b:=0)
    (hlevel.mono (fun _ hs => sub_eq_zero.mpr hs))
  intro hz
  apply hn
  unfold transverse
  simp only [hz, id_eq, Nat.cast_ofNat, Nat.reduceSub, pow_one, mul_one] at h
  linarith

#print axioms differentiableAt_of_regular_level
#print axioms mass_radius_differentiableAt
end HBL.TypeIIDynamicSelection.DynamicMassRadius
