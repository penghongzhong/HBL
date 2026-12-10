import HBL.V7.Original34TerminalCutoff

/-! Terminal gradient measures for a weakly null bubble and strongly
convergent radiation in the actual vector-valued three-dimensional L². -/
noncomputable section
open Filter MeasureTheory
open scoped Topology RealInnerProductSpace
namespace HBL.V7.Item50Energy
abbrev X := EuclideanSpace ℝ (Fin 3)
abbrev E := EuclideanSpace ℂ (Fin 3)
abbrev H := Lp E 2 (volume : Measure X)

variable {ι : Type*} {l : Filter ι} {B R : ι → H} {W g : H}

theorem pairing {M : ℝ} (hb : ∀ᶠ t in l, ‖B t‖ ≤ M)
    (hw : ∀ z : H, Tendsto (fun t => ⟪z,B t⟫) l (𝓝 0))
    (hr : Tendsto R l (𝓝 g)) :
    Tendsto (fun t => ⟪R t,B t⟫) l (𝓝 0) := by
  have he : Tendsto (fun t => ⟪R t-g,B t⟫) l (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    have hu : Tendsto (fun t => ‖R t-g‖ * M) l (𝓝 0) := by
      simpa using (hr.sub_const g).norm.mul_const M
    apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) _ hu
    filter_upwards [hb] with t ht
    exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left ht (norm_nonneg _))
  simpa only [inner_sub_left,sub_add_cancel,zero_add] using he.add (hw g)

theorem no_limit [l.NeBot] (hW : W ≠ 0)
    (hb : ∀ᶠ t in l, ‖B t‖ = ‖W‖)
    (hw : ∀ z : H, Tendsto (fun t => ⟪z,B t⟫) l (𝓝 0))
    (hr : Tendsto R l (𝓝 g)) :
    ∀ v : H, ¬ Tendsto (fun t => B t + R t) l (𝓝 v) := by
  intro v hv
  have hu : Tendsto B l (𝓝 (v-g)) := by simpa using hv.sub hr
  have ht : Tendsto (fun t => ⟪v-g,B t⟫) l (𝓝 ⟪v-g,v-g⟫) :=
    tendsto_const_nhds.inner hu
  have h := inner_self_eq_zero.mp (tendsto_nhds_unique ht (hw _))
  have hn : Tendsto (fun t => ‖B t‖) l (𝓝 ‖W‖) := tendsto_const_nhds.congr' (hb.mono fun _ h => h.symm)
  exact hW (norm_eq_zero.mp ((tendsto_nhds_unique hn hu.norm).trans (by rw [h,norm_zero])))

variable {φ : X → ℝ} {C : ℝ}

theorem weight (hc : Continuous φ) (hC : ∀ x, |φ x| ≤ C) (z : H) :
    MemLp (fun x => φ x • z x) 2 (volume : Measure X) := by
  apply (Lp.memLp z).of_le_mul (c := C)
    (hc.aestronglyMeasurable.smul (Lp.aestronglyMeasurable z))
  filter_upwards with x
  change ‖φ x • z x‖ ≤ C * ‖z x‖
  rw [norm_smul,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (hC x) (norm_nonneg _)

def mult (hc : Continuous φ) (hC : ∀ x, |φ x| ≤ C) (z : H) : H :=
  (weight hc hC z).toLp _

theorem mult_cont (hc : Continuous φ) (hC : ∀ x, |φ x| ≤ C)
    (hr : Tendsto R l (𝓝 g)) : Tendsto (fun t => mult hc hC (R t)) l (𝓝 (mult hc hC g)) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have hu : Tendsto (fun t => C * ‖R t-g‖) l (𝓝 0) := by
    simpa using (hr.sub_const g).norm.const_mul C
  apply squeeze_zero (fun _ => norm_nonneg _) _ hu
  intro t
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [Lp.coeFn_sub (mult hc hC (R t)) (mult hc hC g),
    (weight hc hC (R t)).coeFn_toLp,(weight hc hC g).coeFn_toLp,Lp.coeFn_sub (R t) g]
    with x h u v d
  rw [h,Pi.sub_apply,d,Pi.sub_apply]
  unfold mult
  rw [u,v,← smul_sub,norm_smul,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (hC x) (norm_nonneg _)

theorem integral_eq (hc : Continuous φ) (hC : ∀ x, |φ x| ≤ C) (z y : H) :
    ⟪mult hc hC z,y⟫ = ∫ x, φ x * ⟪z x,y x⟫ := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [(weight hc hC z).coeFn_toLp] with x hx
  unfold mult
  rw [hx,real_inner_smul_left]

theorem diag (hc : Continuous φ) (hC : ∀ x, |φ x| ≤ C) (z : H) :
    ⟪mult hc hC z,z⟫ = ∫ x, φ x * ‖z x‖^2 := by
  simp_rw [integral_eq hc hC,real_inner_self_eq_norm_sq]

theorem expand (hc : Continuous φ) (hC : ∀ x, |φ x| ≤ C) (y z : H) :
    (∫ x, φ x * ‖(y+z : H) x‖^2) =
    (∫ x, φ x * ‖y x‖^2) + 2 * ⟪mult hc hC z,y⟫ + ⟪mult hc hC z,z⟫ := by
  have hm : mult hc hC (y+z) = mult hc hC y + mult hc hC z := by
    apply Lp.ext
    filter_upwards [(weight hc hC (y+z)).coeFn_toLp,(weight hc hC y).coeFn_toLp,
      (weight hc hC z).coeFn_toLp,Lp.coeFn_add (mult hc hC y) (mult hc hC z),
      Lp.coeFn_add y z] with x h u v d e
    rw [d,Pi.add_apply]
    unfold mult
    rw [h,u,v,e,Pi.add_apply,smul_add]
  have hs : ⟪mult hc hC y,z⟫ = ⟪mult hc hC z,y⟫ := by
    rw [integral_eq,integral_eq]
    exact integral_congr_ae (Eventually.of_forall fun x =>
      congrArg (φ x * ·) (real_inner_comm _ _))
  rw [← diag hc hC,← diag hc hC,hm,inner_add_left,inner_add_right,inner_add_right,hs]
  ring

theorem measure_limit (hb : ∀ᶠ t in l, ‖B t‖ = ‖W‖)
    (hw : ∀ z : H, Tendsto (fun t => ⟪z,B t⟫) l (𝓝 0))
    (hr : Tendsto R l (𝓝 g)) (hc : Continuous φ) (hC : ∀ x, |φ x| ≤ C)
    (hm : Tendsto (fun t => ∫ x, φ x * ‖B t x‖^2) l (𝓝 (φ 0 * ‖W‖^2))) :
    Tendsto (fun t => ∫ x, φ x * ‖(B t+R t : H) x‖^2) l
      (𝓝 (φ 0 * ‖W‖^2 + ∫ x, φ x * ‖g x‖^2)) := by
  have h := mult_cont hc hC hr
  have hq : Tendsto (fun t => ⟪mult hc hC (R t),R t⟫) l (𝓝 ⟪mult hc hC g,g⟫) :=
    h.inner hr
  have hp := pairing (hb.mono fun _ h => h.le) hw h
  simp_rw [expand hc hC]
  simpa only [mul_zero,add_zero,diag hc hC] using (hm.add (hp.const_mul 2)).add hq

#print axioms pairing
#print axioms no_limit
#print axioms mult_cont
#print axioms expand
#print axioms measure_limit
end HBL.V7.Item50Energy
