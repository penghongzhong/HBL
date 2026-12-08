import HBL.TypeIIDynamicSelection.QuadraticOrbitExtraction

/-! A critical-energy tube about a phased bubble is sequentially weakly closed.
The phase and the energy remainder may vary with the approximating solution.
The extracted physical weak solution inherits the tube, its rate and its
failure to extend strongly in energy. -/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology InnerProductSpace ENNReal
namespace HBL.TypeIIDynamicSelection.QuadraticWeakTube
open HBL.TypeIIDynamicSelection.TerminalMassRigidity
open HBL.TypeIIDynamicSelection.QuadraticTypeII
open HBL.TypeIIDynamicSelection.QuadraticWeakLimit
open HBL.TypeIIDynamicSelection.QuadraticWeakCompactness
open HBL.TypeIIDynamicSelection.QuadraticOrbitExtraction

/-- The tube is defined on the physical primitive; l denotes inverse width. -/
def bubbleTube (q : RayL2) (l δ : ℝ) : Prop :=
  ∃ (p : ℂ) (e : RayL2), ‖p‖ = 1 ∧ ‖e‖ ≤ δ ∧
    ∀ r : ℝ, 0 < r → energyPrimitive q r =
      p * (bubbleMassField l r : ℂ) + energyPrimitive e r

theorem bubbleTube_of_weak_limit {q : ℕ → RayL2} {z : RayL2} {l δ : ℝ}
    (hw : ∀ w : RayL2, Tendsto (fun n => ⟪w,q n⟫_ℂ) atTop (𝓝 ⟪w,z⟫_ℂ))
    (ht : ∀ᶠ n in atTop, bubbleTube (q n) l δ) : bubbleTube z l δ := by
  classical
  obtain ⟨N,hN⟩ := eventually_atTop.mp ht
  have hcut (n : ℕ) : bubbleTube (q (n+N)) l δ := hN (n+N) (Nat.le_add_left _ _)
  choose p e hp he hrep using hcut
  obtain ⟨k,hk,E,hE⟩ := countable_energy_subsequence (q := fun n _ => e n) (M := fun _ => δ)
    (fun n _ => he n)
  obtain ⟨a,ha,j,hj,hphase⟩ := (isCompact_sphere (0 : ℂ) 1).tendsto_subseq
    (x := fun n => p (k n)) (fun n => mem_sphere_zero_iff_norm.mpr (hp (k n)))
  refine ⟨a,E 0,mem_sphere_zero_iff_norm.mp ha,(hE 0).1,?_⟩
  intro r hr
  have hindex := (tendsto_add_atTop_nat N).comp (hk.tendsto_atTop.comp hj.tendsto_atTop)
  have lhs := (primitive_at_of_weak hw r).comp hindex
  have herr := (primitive_at_of_weak (hE 0).2 r).comp hj.tendsto_atTop
  have rhs := (hphase.mul_const (bubbleMassField l r : ℂ)).add herr
  exact tendsto_nhds_unique_of_forall lhs rhs (fun n => hrep (k (j n)) r hr)

/-- The same limiting trajectory satisfies the unforced PDE, remains in the
closed tube and has the solution-detected quadratic concentration rate. -/
theorem exists_weak_hartree_with_quadratic_rate {Qn : ℕ → ℝ → RayL2}
    {Tn : ℕ → ℝ} {t₀ T M : ℝ} (ht₀ : t₀ < T) (hM : 0 ≤ M)
    (hT : Tendsto Tn atTop (𝓝 T))
    (hsol : ∀ n, satisfiesHartree (Qn n) t₀ (Tn n))
    (hball : ∀ n t, t ∈ Ioo t₀ (Tn n) → ‖Qn n t‖ ≤ M)
    (hpos : ∀ n t, t ∈ Ioo t₀ (Tn n) → ∀ᵐ r : ℝ, r ≤ 0 → Qn n t r = 0)
    (htube : ∀ᶠ t in 𝓝[<] T, ∀ᶠ n in atTop, t ∈ Ioo t₀ (Tn n) →
      bubbleTube (Qn n t) ((T-t)^2)⁻¹ (1/8)) :
    ∃ Q : ℝ → RayL2, (∀ t, ‖Q t‖ ≤ M ∧ ∀ᵐ r : ℝ, r ≤ 0 → Q t r = 0) ∧
      satisfiesHartree Q t₀ T ∧ (∀ᶠ t in 𝓝[<] T, bubbleTube (Q t) ((T-t)^2)⁻¹ (1/8)) ∧
      quadraticRate Q T ∧ ∀ z : RayL2, ¬Tendsto Q (𝓝[<] T) (𝓝 z) := by
  obtain ⟨k,hk,Q,hQ,hs,hjoint⟩ := exists_weak_hartree_limit hM hT hsol hball hpos
  have tube : ∀ᶠ t in 𝓝[<] T, bubbleTube (Q t) ((T-t)^2)⁻¹ (1/8) := by
    filter_upwards [htube, self_mem_nhdsWithin,
      (mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds ht₀) : Ioi t₀ ∈ 𝓝[<] T)] with t ht htT ht0
    have hInt : t ∈ Ioo t₀ T := ⟨ht0,htT⟩
    apply bubbleTube_of_weak_limit (hjoint t hInt id (fun _ => t) tendsto_id tendsto_const_nhds)
    have hend : ∀ᶠ n in atTop, t < Tn (k n) :=
      (hT.comp hk.tendsto_atTop).eventually (lt_mem_nhds hInt.2)
    filter_upwards [hend,hk.tendsto_atTop.eventually ht] with n hn hb
    exact hb ⟨ht0,hn⟩
  exact ⟨Q,hQ,hs,tube,quadratic_tube_rate_and_nonextension tube⟩

#print axioms bubbleTube_of_weak_limit
#print axioms exists_weak_hartree_with_quadratic_rate
end HBL.TypeIIDynamicSelection.QuadraticWeakTube
