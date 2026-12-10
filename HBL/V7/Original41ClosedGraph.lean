module
public import Mathlib.Analysis.Normed.Operator.Banach
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-! Qualitative closure implies operator bounds. The row at fixed spatial
point is lifted to L¹ before applying the closed graph theorem. -/
@[expose] public section
noncomputable section
open Filter MeasureTheory
open scoped Topology
namespace HBL.V7.Item41
variable {E F G Y : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] {ι : Type*}

theorem lift_linear (ev : ι → F →L[ℝ] Y)
    (sep : ∀ a b, (∀ i, ev i a = ev i b) → a = b)
    (f : E → F) (hf : ∀ i, ∃ l : E →L[ℝ] Y, ∀ x, ev i (f x) = l x) :
    ∃ T : E →L[ℝ] F, ∀ x, T x = f x := by
  choose l hl using hf
  let g : E →ₗ[ℝ] F := {
    toFun := f
    map_add' := fun a b => sep _ _ (fun i => by simp only [map_add, hl])
    map_smul' := fun c a => sep _ _ (fun i => by simp only [map_smul, hl, RingHom.id_apply]) }
  have hc : Continuous g := by
    apply g.continuous_of_seq_closed_graph
    intro u x y hu hy
    apply sep
    intro i
    refine tendsto_nhds_unique (((ev i).continuous.tendsto y).comp hy) ?_
    change Tendsto ((ev i) ∘ g ∘ u) atTop (𝓝 (ev i (f x)))
    rw [hl i]
    have hEq : (ev i) ∘ g ∘ u = (l i) ∘ u := funext fun n => hl i (u n)
    rw [hEq]
    exact ((l i).continuous.tendsto x).comp hu
  exact ⟨⟨g,hc⟩,fun _ => rfl⟩

theorem lift_bilinear (ev : ι → G →L[ℝ] Y)
    (sep : ∀ a b, (∀ i, ev i a = ev i b) → a = b)
    (f : E → F → G)
    (hr : ∀ x i, ∃ l : F →L[ℝ] Y, ∀ y, ev i (f x y) = l y)
    (hl : ∀ y i, ∃ l : E →L[ℝ] Y, ∀ x, ev i (f x y) = l x) :
    ∃ T : E →L[ℝ] F →L[ℝ] G, ∀ x y, T x y = f x y := by
  choose L hL using fun x => lift_linear ev sep (f x) (hr x)
  let test := fun p : F × ι => (ev p.2).comp (ContinuousLinearMap.apply ℝ G p.1)
  have hs : ∀ a b, (∀ i, test i a = test i b) → a = b := by
    intro a b h
    exact ContinuousLinearMap.ext (fun x => sep _ _ (fun i => h (x,i)))
  have hh (p : F × ι) : ∃ l : E →L[ℝ] Y, ∀ x, test p (L x) = l x := by
    obtain ⟨l,h⟩ := hl p.1 p.2
    refine ⟨l,fun x => ?_⟩
    change ev p.2 (L x p.1) = _
    rw [hL,h]
  obtain ⟨T,hT⟩ := lift_linear test hs L hh
  exact ⟨T, fun x y => by rw [hT,hL]⟩

/-- Pointwise continuity in the input, together with integrability for
each input, implies continuity of the integral as a linear functional. -/
theorem lift_integral {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (row : X → E →L[ℝ] ℝ) (hi : ∀ x, Integrable (fun t => row t x) μ) :
    ∃ l : E →L[ℝ] ℝ, ∀ x, (∫ t, row t x ∂μ) = l x := by
  let f := fun x => (hi x).toL1 (fun t => row t x)
  have hf (x : E) : ⇑(f x) =ᵐ[μ] (fun t => row t x) := (hi x).coeFn_toL1
  let g : E →ₗ[ℝ] Lp ℝ 1 μ := {
    toFun := f
    map_add' := by
      intro a b
      apply Lp.ext
      filter_upwards [hf (a+b),Lp.coeFn_add (f a) (f b),hf a,hf b] with t ht ht' ha hb
      simpa only [Pi.add_apply,ht,ha,hb,map_add] using ht'.symm
    map_smul' := by
      intro c a
      change f (c • a) = c • f a
      apply Lp.ext
      filter_upwards [hf (c • a),Lp.coeFn_smul c (f a),hf a] with t ht ht' ha
      simpa only [Pi.smul_apply,ht,ha,map_smul] using ht'.symm }
  have hc : Continuous g := by
    apply g.continuous_of_seq_closed_graph
    intro u x y hu hy
    obtain ⟨r,hr,ht⟩ := (tendstoInMeasure_of_tendsto_Lp hy).exists_seq_tendsto_ae
    apply Lp.ext
    have hall := ae_all_iff.mpr (fun n : ℕ => hf (u (r n)))
    filter_upwards [ht,hall,hf x] with t ht' hall' hx
    have he : (fun n => ((g ∘ u) (r n)) t) = (row t) ∘ u ∘ r := funext hall'
    rw [he] at ht'
    exact (tendsto_nhds_unique ht' (((row t).continuous.tendsto x).comp
      (hu.comp hr.tendsto_atTop))).trans hx.symm
  let T : E →L[ℝ] Lp ℝ 1 μ := ⟨g,hc⟩
  refine ⟨L1.integralCLM.comp T,fun x => ?_⟩
  exact (MeasureTheory.integral_eq _ (hi x)).trans (L1.integral_eq _)

#print axioms lift_bilinear
#print axioms lift_integral
end HBL.V7.Item41
