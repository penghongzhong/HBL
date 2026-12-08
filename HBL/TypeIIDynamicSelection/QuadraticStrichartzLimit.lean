import HBL.TypeIIDynamicSelection.QuadraticOrbitExtraction
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Convex.Mul
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-! Weak lower semicontinuity of the physical radial sixth-power gradient integral
and transmission of the endpoint spacetime estimate to a limiting trajectory. -/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology InnerProductSpace ENNReal
namespace HBL.TypeIIDynamicSelection.QuadraticStrichartzLimit
open HBL.TypeIIDynamicSelection.TerminalMassRigidity
open HBL.TypeIIDynamicSelection.QuadraticTypeII
open HBL.TypeIIDynamicSelection.QuadraticWeakLimit

private def grad (q : RayL2) (r : ℝ) : ℂ := (q r - rayField q r) / (r : ℂ)

private def integrand (q : RayL2) (r : ℝ) : ℝ≥0∞ := ENNReal.ofReal (r^2 * ‖grad q r‖^6)

private theorem integrand_meas (q : RayL2) : Measurable (integrand q) := by
  have hq := (Lp.stronglyMeasurable q).measurable
  have hc := (continuous_primitive q).measurable
  unfold integrand grad rayField
  fun_prop

private theorem integral_formula (q : RayL2) :
    radialGradientSixth q = ∫⁻ r in Ioi (0:ℝ), integrand q r := by
  unfold radialGradientSixth integrand grad
  simp only [ENNReal.ofReal_mul (sq_nonneg _), ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

private theorem box_pair (r : ℝ) :
    ∃ w : RayL2, ∀ q : RayL2, ⟪w,q⟫_ℂ = energyPrimitive q r := by
  let hfin : volume (Ioc (0:ℝ) r) ≠ ⊤ := by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top
  exact ⟨indicatorConstLp 2 measurableSet_Ioc hfin (1 : ℂ),
    fun q => L2.inner_indicatorConstLp_one measurableSet_Ioc hfin q⟩

private theorem grad_convex_combo (q z : RayL2) (a b : ℝ) :
    ∀ᵐ r : ℝ, grad (a • q + b • z) r = a • grad q r + b • grad z r := by
  filter_upwards [Lp.coeFn_add (a • q) (b • z),Lp.coeFn_smul a q,Lp.coeFn_smul b z] with r h hq hz
  obtain ⟨w,hw⟩ := box_pair r
  change (a • q + b • z) r = (a • q) r + (b • z) r at h
  change (a • q) r = a • q r at hq
  change (b • z) r = b • z r at hz
  unfold grad rayField
  rw [h,hq,hz,← hw,inner_add_right,← hw,← hw]
  rw [show ⟪w,a • q⟫_ℂ = a • ⟪w,q⟫_ℂ from ((innerSL ℂ w).restrictScalars ℝ).map_smul a q,
    show ⟪w,b • z⟫_ℂ = b • ⟪w,z⟫_ℂ from ((innerSL ℂ w).restrictScalars ℝ).map_smul b z]
  simp only [Complex.real_smul]
  ring

private theorem convex_sublevel (c : ℝ≥0∞) :
    Convex ℝ (radialGradientSixth ⁻¹' Iic c) := by
  intro q hq z hz a b ha hb hab
  change radialGradientSixth q ≤ c at hq
  change radialGradientSixth z ≤ c at hz
  change radialGradientSixth (a • q + b • z) ≤ c
  have hpt : ∀ᵐ r ∂volume.restrict (Ioi (0:ℝ)), integrand (a • q + b • z) r ≤
      ENNReal.ofReal a * integrand q r + ENNReal.ofReal b * integrand z r := by
    filter_upwards [ae_restrict_of_ae (grad_convex_combo q z a b)] with r hr
    have h1 : ‖grad (a • q + b • z) r‖ ≤ a * ‖grad q r‖ + b * ‖grad z r‖ := by
      rw [hr]
      simpa only [norm_smul,Real.norm_of_nonneg ha,Real.norm_of_nonneg hb] using
        norm_add_le (a • grad q r) (b • grad z r)
    have h2 : (a * ‖grad q r‖ + b * ‖grad z r‖)^6 ≤ a*‖grad q r‖^6+b*‖grad z r‖^6 :=
      (convexOn_pow (𝕜 := ℝ) 6).2 (norm_nonneg _) (norm_nonneg _) ha hb hab
    unfold integrand
    rw [← ENNReal.ofReal_mul ha,← ENNReal.ofReal_mul hb,← ENNReal.ofReal_add (by positivity) (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    calc
      _ ≤ r^2 * (a * ‖grad q r‖^6 + b * ‖grad z r‖^6) :=
        mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ (norm_nonneg _) h1 6).trans h2) (sq_nonneg _)
      _ = _ := by ring
  rw [integral_formula]
  apply (lintegral_mono_ae hpt).trans
  rw [lintegral_add_left (f := fun r => ENNReal.ofReal a * integrand q r) (measurable_const.mul (integrand_meas q)) (fun r => ENNReal.ofReal b * integrand z r), lintegral_const_mul _ (integrand_meas q),
    lintegral_const_mul _ (integrand_meas z), ← integral_formula, ← integral_formula]
  calc
    _ ≤ ENNReal.ofReal a * c + ENNReal.ofReal b * c := by gcongr
    _ = c := by rw [← add_mul,← ENNReal.ofReal_add ha hb,hab,ENNReal.ofReal_one,one_mul]

private theorem closed_sublevel (c : ℝ≥0∞) : IsClosed (radialGradientSixth ⁻¹' Iic c) := by
  apply isSeqClosed_iff_isClosed.mp
  intro q z hq hw
  obtain ⟨k,hk,hae⟩ := (tendstoInMeasure_of_tendsto_Lp hw).exists_seq_tendsto_ae
  have hi : ∀ᵐ r ∂volume.restrict (Ioi (0:ℝ)),
      Tendsto (fun n => integrand (q (k n)) r) atTop (𝓝 (integrand z r)) := by
    filter_upwards [ae_restrict_of_ae hae] with r her
    obtain ⟨w,hrep⟩ := box_pair r
    have hweak := ((tendsto_const_nhds (x := w)).inner (hw.comp hk.tendsto_atTop) : Tendsto
      (fun n => ⟪w,q (k n)⟫_ℂ) atTop (𝓝 ⟪w,z⟫_ℂ))
    simp only [hrep] at hweak
    exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      (((her.sub (hweak.div_const (r:ℂ))).div_const (r:ℂ)).norm.pow 6 |>.const_mul (r^2))
  change radialGradientSixth z ≤ c
  rw [integral_formula]
  calc
    _ = ∫⁻ r in Ioi (0:ℝ), liminf (fun n => integrand (q (k n)) r) atTop :=
      lintegral_congr_ae (hi.mono fun _ h => h.liminf_eq.symm)
    _ ≤ _ := lintegral_liminf_le' (fun n => (integrand_meas (q (k n))).aemeasurable)
    _ ≤ c := liminf_le_of_frequently_le' (.of_forall fun n => (integral_formula _ ▸ hq (k n)))

/-- Weak radial energy convergence sends the exact physical gradient sixth-integral
to at most its liminf, including when the latter is infinite. -/
theorem radialGradientSixth_le_liminf {q : ℕ → RayL2} {z : RayL2}
    (hw : ∀ w : RayL2, Tendsto (fun n => ⟪w,q n⟫_ℂ) atTop (𝓝 ⟪w,z⟫_ℂ)) :
    radialGradientSixth z ≤ liminf (fun n => radialGradientSixth (q n)) atTop := by
  apply (le_liminf_iff).2
  intro c hc
  have hnot : z ∉ radialGradientSixth ⁻¹' Iic c := not_le.mpr hc
  obtain ⟨f,u,hs,hu⟩ := RCLike.geometric_hahn_banach_closed_point (𝕜:=ℂ) (convex_sublevel c) (closed_sublevel c) hnot
  have hconv : Tendsto (fun n => f (q n)) atTop (𝓝 (f z)) := by
    simpa only [InnerProductSpace.toDual_symm_apply] using hw ((InnerProductSpace.toDual ℂ RayL2).symm f)
  have he := (Complex.continuous_re.continuousAt.tendsto.comp hconv).eventually (Ioi_mem_nhds hu)
  filter_upwards [he] with n hn
  exact lt_of_not_ge fun h => (not_lt_of_ge hn.le) (hs (q n) h)

/-- Joint weak limits along moving times are weakly continuous at every interior
time, without any time continuity assumption on the limiting trajectory. -/
theorem inner_continuousAt_of_joint {Qn : ℕ → ℝ → RayL2} {Q : ℝ → RayL2} {t₀ T t : ℝ}
    (ht : t ∈ Ioo t₀ T)
    (hjoint : ∀ s ∈ Ioo t₀ T, ∀ a : ℕ → ℕ, ∀ y : ℕ → ℝ, Tendsto a atTop atTop →
      Tendsto y atTop (𝓝 s) → ∀ w : RayL2,
        Tendsto (fun n => ⟪w,Qn (a n) (y n)⟫_ℂ) atTop (𝓝 ⟪w,Q s⟫_ℂ))
    (w : RayL2) : ContinuousAt (fun s => ⟪w,Q s⟫_ℂ) t := by
  have hJ : Tendsto (fun p : ℕ × ℝ => ⟪w,Qn p.1 p.2⟫_ℂ) (atTop ×ˢ 𝓝 t) (𝓝 ⟪w,Q t⟫_ℂ) := by
    apply tendsto_iff_seq_tendsto.mpr
    intro u hu
    exact hjoint t ht _ _ (tendsto_prod_iff'.mp hu).1 (tendsto_prod_iff'.mp hu).2 w
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨P,hP,V,hV,hPV⟩ := eventually_prod_iff.mp ((Metric.tendsto_nhds.mp hJ) (ε/2) (by positivity))
  filter_upwards [hV,isOpen_Ioo.mem_nhds ht] with s hs hsInt
  have hD := (hjoint s hsInt id (fun _ => s) tendsto_id tendsto_const_nhds w).dist
    (tendsto_const_nhds (x := ⟪w,Q t⟫_ℂ))
  exact (le_of_tendsto_of_tendsto hD tendsto_const_nhds (hP.mono fun n hn => (hPV hn hs).le)).trans_lt
    (half_lt_self hε)

/-- If the approximants have uniformly bounded physical endpoint Strichartz
norm on every compact interior window, their joint weak limit has the precise
localStrichartz property used by the physical existence target. -/
theorem localStrichartz_of_joint_weak_energy {Qn : ℕ → ℝ → RayL2} {Q : ℝ → RayL2} {t₀ T : ℝ}
    (hjoint : ∀ s ∈ Ioo t₀ T, ∀ k : ℕ → ℕ, ∀ y : ℕ → ℝ, Tendsto k atTop atTop →
      Tendsto y atTop (𝓝 s) → ∀ w : RayL2,
        Tendsto (fun n => ⟪w,Qn (k n) (y n)⟫_ℂ) atTop (𝓝 ⟪w,Q s⟫_ℂ))
    (hbound : ∀ a b : ℝ, t₀ < a → a < b → b < T → ∃ C : ℝ≥0∞, C < ⊤ ∧
      ∀ᶠ n in atTop, AEMeasurable (fun t => radialGradientSixth (Qn n t)) (volume.restrict (Icc a b)) ∧
        (∫⁻ t in Icc a b, (radialGradientSixth (Qn n t))^(1/3 : ℝ)) ≤ C) :
    localStrichartz Q t₀ T := by
  intro a b ha hab hb
  obtain ⟨C,hC,hB⟩ := hbound a b ha hab hb
  obtain ⟨N,hN⟩ := eventually_atTop.mp hB
  have hin {t : ℝ} (ht : t ∈ Icc a b) : t ∈ Ioo t₀ T := ⟨ha.trans_le ht.1,ht.2.trans_lt hb⟩
  have hsc : LowerSemicontinuous (fun t : Icc a b => radialGradientSixth (Q t)) := by
    apply lowerSemicontinuous_iff_isClosed_preimage.mpr
    intro c
    apply isSeqClosed_iff_isClosed.mp
    intro s t hsc hs
    have hw (w : RayL2) := (inner_continuousAt_of_joint (hin t.property) hjoint w).tendsto.comp
      (continuous_subtype_val.continuousAt.tendsto.comp hs)
    exact (radialGradientSixth_le_liminf hw).trans (liminf_le_of_frequently_le' (.of_forall hsc))
  refine ⟨aemeasurable_restrict_of_measurable_subtype measurableSet_Icc hsc.measurable,?_⟩
  let p : ℝ := 1/3
  let X (n : ℕ) (t : ℝ) := radialGradientSixth (Qn (n+N) t)
  have hmono : Monotone (fun x : ℝ≥0∞ => x^p) := fun _ _ h => ENNReal.rpow_le_rpow h (by norm_num [p])
  have hle : ∀ᵐ t ∂volume.restrict (Icc a b), radialGradientSixth (Q t)^p ≤ liminf (fun n => (X n t)^p) atTop := by
    filter_upwards [ae_restrict_mem (measurableSet_Icc (a:=a) (b:=b))] with t ht
    have hw := hjoint t (hin ht) (fun n => n+N) (fun _ => t) (tendsto_add_atTop_nat N) tendsto_const_nhds
    exact (hmono (radialGradientSixth_le_liminf hw)).trans_eq
      (hmono.map_liminf_of_continuousAt (fun n => X n t) ENNReal.continuous_rpow_const.continuousAt)
  calc
    _ ≤ ∫⁻ t in Icc a b, liminf (fun n => (X n t)^p) atTop := lintegral_mono_ae hle
    _ ≤ liminf (fun n => ∫⁻ t in Icc a b, (X n t)^p) atTop :=
      lintegral_liminf_le' (fun n => ENNReal.continuous_rpow_const.measurable.comp_aemeasurable
        (hN (n+N) (Nat.le_add_left _ _)).1)
    _ ≤ C := liminf_le_of_frequently_le' (.of_forall fun n => (hN (n+N) (Nat.le_add_left _ _)).2)
    _ < ⊤ := hC

#print axioms inner_continuousAt_of_joint
#print axioms localStrichartz_of_joint_weak_energy

#print axioms radialGradientSixth_le_liminf
end HBL.TypeIIDynamicSelection.QuadraticStrichartzLimit
