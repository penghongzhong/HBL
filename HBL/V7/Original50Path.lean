import HBL.V7.Original50Terminal

/-! Construction of the dilated gradient as a path of L² vectors. -/
noncomputable section
open Filter MeasureTheory Set
open scoped Topology
namespace HBL.V7.Item50Terminal
open Item50Energy

theorem scaled_mem (f : X → ℂ) (hf : Differentiable ℝ f) (W : H)
    (hw : ∀ᵐ x : X, W x = grad f x) (θ : ℝ) {k : ℝ} (hk : 0 < k) :
    MemLp (grad (wave f k θ)) 2 (volume : Measure X) := by
  have hm : StronglyMeasurable (fun x : X => W (k • x)) :=
    (Lp.stronglyMeasurable W).comp_measurable (show Measurable (fun x : X => k • x) by fun_prop)
  have he : MemLp (fun x : X => W (k • x)) 2 (volume : Measure X) := by
    apply (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).mpr
    exact (Item50Weak.integrable_sq W).comp_smul hk.ne'
  have hs : ∀ᵐ x : X, W (k • x) = grad f (k • x) := by
    apply ae_of_ae_map (f := fun x : X => k • x)
      (p := fun y => W y = grad f y) (by fun_prop)
    rw [Measure.map_addHaar_smul volume hk.ne']
    exact Measure.ae_smul_measure hw _
  refine (((he.const_smul k).const_smul (Real.sqrt k)).const_smul
    (Complex.exp ((θ : ℂ)*Complex.I))).ae_eq ?_
  filter_upwards [hs] with x h
  change Complex.exp ((θ : ℂ)*Complex.I) • (Real.sqrt k • (k • W (k • x))) = _
  rw [h,chain f hf]

theorem make_path (f : X → ℂ) (hf : Differentiable ℝ f) (W : H)
    (hw : ∀ᵐ x : X, W x = grad f x) (T ν γ : ℝ) (hν : 1 < ν) :
    ∃ B : ℝ → H, ∀ t ∈ Ico 0 T, ∀ᵐ x : X, B t x =
        grad (wave f (freq T ν t) (γ*Real.log (T-t))) x := by
  have each (t : ℝ) : ∃ v : H, t ∈ Ico 0 T → ∀ᵐ x : X, v x =
      grad (wave f (freq T ν t) (γ*Real.log (T-t))) x := by
    by_cases ht : t ∈ Ico 0 T
    · obtain ⟨ha,hk⟩ := scale_formula hν ht.2
      have hp : 0 < freq T ν t := hk.symm ▸ inv_pos.mpr ha
      have hl := scaled_mem f hf W hw (γ*Real.log (T-t)) hp
      exact ⟨hl.toLp _,fun _ => hl.coeFn_toLp⟩
    · exact ⟨0,fun h => (ht h).elim⟩
  choose B hb using each
  exact ⟨B,hb⟩

/-- Any strictly longer continuous lifespan would give a strong terminal limit. -/
theorem maximal {U : ℝ → H} {T L : ℝ} (hT : 0 < T)
    (hn : ∀ v, ¬ Tendsto U (𝓝[<] T) (𝓝 v))
    (hl : T ≤ L) (hc : ContinuousOn U (Ico 0 L)) : L = T := by
  refine le_antisymm (le_of_not_gt fun h => hn (U T) ?_) hl
  have hi : ContinuousAt U T := hc.continuousAt (Ico_mem_nhds hT h)
  exact hi.tendsto.mono_left nhdsWithin_le_nhds

def Endpoints (f : X → ℂ) (T ν γ : ℝ) : Prop :=
  ∃ (W : H) (B : ℝ → H), W ≠ 0 ∧ (∀ᵐ x : X, W x = grad f x) ∧
    (∀ t ∈ Ico 0 T, ∀ᵐ x : X, B t x = grad (wave f (freq T ν t) (γ*Real.log (T-t))) x) ∧
    ∀ (U : ℝ → H) (g : H), Tendsto (fun t => U t - B t) (𝓝[<] T) (𝓝 g) →
      (∀ δ : ℝ, (∀ t ∈ Ico 0 T, ‖U t - B t‖ ≤ δ) → ∀ t ∈ Ico 0 T, ‖U t‖ ≤ ‖W‖ + δ) ∧
      (∀ v : H, ¬ Tendsto U (𝓝[<] T) (𝓝 v)) ∧
      (∀ L : ℝ, T ≤ L → ContinuousOn U (Ico 0 L) → L = T) ∧
      ∀ (φ : X → ℝ), Continuous φ → ∀ C : ℝ, (∀ x, |φ x| ≤ C) →
        Tendsto (fun t => ∫ x, φ x * ‖U t x‖^2) (𝓝[<] T)
          (𝓝 (φ 0 * ‖W‖^2 + ∫ x, φ x * ‖g x‖^2))

theorem consequences {f : X → ℂ} {T ν : ℝ} (γ : ℝ) (hT : 0 < T) (hν : 1 < ν)
    (hf : Differentiable ℝ f) (hw : ∃ W : H, W ≠ 0 ∧ ∀ᵐ x : X, W x = grad f x) :
    Endpoints f T ν γ := by
  obtain ⟨W,hW,h⟩ := hw
  obtain ⟨B,hb⟩ := make_path f hf W h T ν γ hν
  refine ⟨W,B,hW,h,hb,?_⟩
  intro U g hr
  have hq := terminal (γ := γ) hT hν f hf W hW h B (fun t => U t - B t) g hb hr
  simp only [add_sub_cancel] at hq
  exact ⟨fun δ hd t ht => (hq.1 t ht).trans (add_le_add le_rfl (hd t ht)),
    hq.2.1,fun _ hl hc => maximal hT hq.2.1 hl hc,hq.2.2⟩

#print axioms consequences
#print axioms scaled_mem
#print axioms make_path
#print axioms maximal
end HBL.V7.Item50Terminal
