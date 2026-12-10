import HBL.V7.Original38Monopole
import HBL.V7.Original39SlowZeroBlock

/-!
The input to item 39 is the potential evaluated at zero, before multiplying
by κ. The generator contains κ exactly once. Only late times are relevant,
so the scalar input is extended constantly to the left of S.
-/
noncomputable section
open Set MeasureTheory HBL.Modulation.AffineTail
namespace HBL.V7.Original38
open HBL.V7.Original39

def lateCoefficient (ν S : ℝ) (z : ℝ → ℝ → ℂ) (s : ℝ) :=
  lengthScale ν (max s S) * moment0 (z (max s S))

theorem late_continuous {ν S : ℝ} (hν : 1 < ν) (hS : 256 ≤ S)
    {z : ℝ → ℝ → ℂ} (hz : ContinuousOn (fun t => moment0 (z t)) (Ici S)) :
    Continuous (lateCoefficient ν S z) := by
  have hu : Continuous (fun t : ℝ => max t S) := continuous_id.max continuous_const
  have hm : Continuous (fun s : ℝ => moment0 (z (max s S))) :=
    hz.comp_continuous hu fun t => le_max_right t S
  have h : Continuous (fun s : ℝ => 2 * ν * max s S) := continuous_const.mul hu
  have ht : Continuous (fun s => lengthScale ν (max s S)) :=
    h.rpow_const fun s => Or.inl (by
      have h₁ : 0 < ν := by linarith
      have h₂ : 0 < max s S := by linarith [le_max_right s S]
      exact (show 0 < (2:ℝ)*ν*max s S by positivity).ne')
  exact ht.mul hm

/-- The same physical contribution appears in the kernel and in the
bounded fundamental matrix. This concerns the leading block only. -/
theorem monopole_rotation {ν θ S : ℝ} (hν : 1 < ν) (hθ : 0 < θ) (hS : 256 ≤ S)
    {z : ℝ → ℝ → ℂ} (hz : ContinuousOn (fun t => moment0 (z t)) (Ici S))
    (hi : ∀ s ≥ S, IntegrableOn (fourth (z s)) (Ioi (exteriorRadius ν θ s)))
    (hg : ∀ s ≥ S, ∀ ρ ∈ Ioo 0 (exteriorRadius ν θ s), z s ρ = 0) :
    let c := lateCoefficient ν S z
    let U := fundamental c
    (∀ s ≥ S, c s = potential (lengthScale ν s) (z s) 0 ∧
      c s = lengthScale ν s * moment0 (z s)) ∧
    (∀ s, U s s = 1) ∧
    (∀ s t u, U s t * U t u = U s u) ∧
    (∀ s ≥ S, ∀ σ i j, HasDerivAt (fun t => U t σ i j)
      (hartreeKappa * potential (lengthScale ν s) (z s) 0 * (M0 * U s σ) i j) s) ∧
    (∃ C : ℝ, ∀ s σ i j, |U s σ i j| ≤ C) := by
  let c := lateCoefficient ν S z
  have he (s : ℝ) (hs : S ≤ s) : c s = potential (lengthScale ν s) (z s) 0 ∧
      c s = lengthScale ν s * moment0 (z s) := by
    obtain ⟨_,_,_,_,_,_,_,_,h0,_⟩ :=
      (original38_exterior_monopole hν hθ).2.1 s (hS.trans hs) (z s) (hi s hs) (hg s hs)
    simp only [c,lateCoefficient,max_eq_left hs,h0,and_self]
  obtain ⟨_,_,_,_,_,_,h39⟩ := original39_slow_zero_block
  obtain ⟨ha,hb,hc,hd⟩ := h39 c (late_continuous hν hS hz)
  refine ⟨he,ha,hb,fun s hs σ i j => ?_,hd⟩
  rw [← (he s hs).1]
  exact hc s σ i j

#print axioms late_continuous
#print axioms monopole_rotation
end HBL.V7.Original38
