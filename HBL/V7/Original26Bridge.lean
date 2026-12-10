module
public import HBL.V7.Original26Mellin
public import HBL.V7.Original27Resonance
import all HBL.V7.Original27Resonance

/-! Feed the actual Mellin output to the local Frobenius inversion. -/
@[expose] public section
noncomputable section
open Complex HBL.V7.Original27
namespace HBL.V7.Item26

theorem sum_range (γ : ℝ) (q a : ℂ) (c : ℕ → ℂ) (m : ℕ) :
    InRange γ q (fun r => ∑ i ∈ Finset.range m, c i * mon a i r) := by
  induction m with
  | zero =>
    apply ((all_powers γ q a 0).scale 0).congr
    intro r _
    simp
  | succ m ih =>
    apply (ih.add ((all_powers γ q a m).scale (c m))).congr
    intro r _
    rw [Finset.sum_range_succ]

theorem frobenius_source (γ : ℝ) (q s : ℂ) (hs : s ∈ strip) (n : ℕ)
    (ray : ℝ → X) (hr : ∀ r : ℝ, 0 < r → ‖ray r‖ = r)
    (h : ∀ r : ℝ, 0 < r → RealSemigroup (ray r)) :
    InRange γ q (fun r => logIntegral (ray r) n s) := by
  let c := fun i => (n.choose i:ℂ) * (-1:ℂ)^(n-i) * iteratedDeriv (n-i) symbol s
  apply (sum_range γ q (-(s-1)) c (n+1)).congr
  intro r hp
  have hn : ray r ≠ 0 := norm_pos_iff.mp (by rwa [hr r hp])
  rw [expansion hn (h r hp) hs n, L, hr r hp, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold mon c
  ring

#print axioms sum_range
#print axioms frobenius_source
end HBL.V7.Item26
