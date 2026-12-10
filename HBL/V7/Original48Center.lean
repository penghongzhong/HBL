module
public import HBL.V7.Original48Quadratic
public import Mathlib.Analysis.InnerProductSpace.Calculus

/-! The center estimate only needs a strong energy identity for data in
a dense subset. The pairing space can differ from the data space and
the Hamiltonian term is not required to be a bounded operator. -/
@[expose] public section
noncomputable section
open Real Set
open scoped RealInnerProductSpace
namespace HBL.V7.Item48

variable {S μ K A B s t : ℝ}
variable {X Y : Type*} [NormedAddCommGroup X] [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]

/-- For a strong trajectory z one takes w=Lz, j=Jw, v=L'z, h=Lz'.
The two pairing identities are skew cancellation and symmetry on this
trajectory. Only the form contributions of v and f are estimated. -/
structure Work (Y : Type*) [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    (S μ K A B : ℝ) (n : ℝ → ℝ) where
  z : ℝ → Y
  w : ℝ → Y
  j : ℝ → Y
  f : ℝ → Y
  v : ℝ → Y
  h : ℝ → Y
  drift : Drift S K
  dz : ∀ u ≥ S, HasDerivAt z (j u + f u) u
  dw : ∀ u ≥ S, HasDerivAt w (v u + h u) u
  skew : ∀ u ≥ S, ⟪w u,j u⟫ = 0
  symm : ∀ u ≥ S, ⟪h u,z u⟫ = ⟪w u,j u + f u⟫
  below : ∀ u ≥ S, A * (n u)^2 ≤ ⟪w u,z u⟫
  above : ∀ u ≥ S, ⟪w u,z u⟫ ≤ B * (n u)^2
  form : ∀ u ≥ S, |⟪v u,z u⟫ + 2*⟪w u,f u⟫| ≤
    2*(μ/u + drift.r u)*⟪w u,z u⟫

theorem work_identity {n : ℝ → ℝ} (H : Work Y S μ K A B n) (hs : S ≤ s) :
    HasDerivAt (fun u => ⟪H.w u,H.z u⟫)
      (⟪H.v s,H.z s⟫ + 2*⟪H.w s,H.f s⟫) s := by
  convert (H.dw s hs).inner ℝ (H.dz s hs) using 1
  rw [inner_add_left,H.symm s hs,inner_add_right,H.skew s hs]
  ring

structure Center (Y : Type*) [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    (S μ K A B : ℝ) (U : ℝ → ℝ → X → X) where
  core : Set X
  dense : Dense core
  continuous : ∀ u ≥ S, ∀ τ ≥ S, Continuous (U u τ)
  initial : ∀ τ ≥ S, ∀ x, U τ τ x = x
  work : ∀ τ ≥ S, ∀ x ∈ core,
    Work Y S μ K A B (fun u => ‖U u τ x‖)

theorem center_rates {U : ℝ → ℝ → X → X}
    (hS : 0 < S) (hA : 0 < A) (hB : 0 < B) (hK : 1 ≤ K)
    (C : Center Y S μ K A B U) (hs : S ≤ s) (ht : s ≤ t) :
    (∀ x, ‖U s t x‖ ≤ cost A B K*(t/s)^μ*‖x‖) ∧
    (∀ x, ‖U t s x‖ ≤ cost A B K*(t/s)^μ*‖x‖) := by
  have ht' := hs.trans ht
  have both (τ : ℝ) (hτ : S ≤ τ) (x : X) (hx : x ∈ C.core) :
      ‖U t τ x‖ ≤ cost A B K*(t/s)^μ*‖U s τ x‖ ∧
      ‖U s τ x‖ ≤ cost A B K*(t/s)^μ*‖U t τ x‖ := by
    let H := C.work τ hτ x hx
    let W : Quadratic S μ K A B (fun u => ‖U u τ x‖) :=
      { E := fun u => ⟪H.w u,H.z u⟫
        d := fun u => ⟪H.v u,H.z u⟫ + 2*⟪H.w u,H.f u⟫
        drift := H.drift, below := H.below, above := H.above
        diff := fun _ hu => work_identity H hu
        control := H.form }
    exact quadratic_rates (fun _ => norm_nonneg _) hS hA hB hK W hs ht
  constructor
  · intro y
    refine C.dense.induction ?_ ?_ y
    · intro x hx
      simpa only [C.initial t ht' x] using (both t ht' x hx).2
    · exact isClosed_le (C.continuous s hs t ht').norm (continuous_const.mul continuous_norm)
  · intro y
    refine C.dense.induction ?_ ?_ y
    · intro x hx
      simpa only [C.initial s hs x] using (both s hs x hx).1
    · exact isClosed_le (C.continuous t ht' s hs).norm (continuous_const.mul continuous_norm)

#print axioms work_identity
#print axioms center_rates
end HBL.V7.Item48
