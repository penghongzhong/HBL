import HBL.TypeIIDynamicSelection.DynamicMassRadius
import HBL.TypeIIDynamicSelection.QuadraticWeakLimit
import HBL.TypeIIDynamicSelection.GalerkinConsistency

/-! The same ball-mass equation persists when both the Galerkin field and the
measuring radius vary. A positive normalized mass at radii tending to zero
precludes strong continuation for every positive level. -/
noncomputable section
open Set MeasureTheory Filter
open scoped Topology InnerProductSpace
namespace HBL.TypeIIDynamicSelection.MassRadiusLimit
open TerminalMassRigidity QuadraticTypeII QuadraticWeakLimit GalerkinConsistency DynamicMassRadius

def ballMass (q : RayL2) (R : ℝ) := massInside (fun _ => energyPrimitive q) 0 R

theorem ballMass_eq_setIntegral (q : RayL2) {R : ℝ} (hR : 0 ≤ R) :
    ballMass q R = ∫ x in Ioc (0:ℝ) R, ‖energyPrimitive q x‖^2 :=
  intervalIntegral.integral_of_le hR

theorem massAt_lim {A : ℕ → RayL2} {q : RayL2} (hw : WeakTo A q) {R : ℝ} (hR : 0<R) :
    Tendsto (fun n => ballMass (A n) R) atTop (𝓝 (ballMass q R)) := by
  simp only [ballMass_eq_setIntegral _ hR.le]
  obtain ⟨M,hM⟩ := energy_bounded_of_weak hw
  have hM0 : 0≤M := (norm_nonneg _).trans (hM 0)
  apply tendsto_integral_of_dominated_convergence (fun _ : ℝ => (Real.sqrt R*M)^2)
  · intro n
    exact ((continuous_primitive (A n)).norm.pow 2).aestronglyMeasurable
  · exact integrable_const _
  · intro n
    filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioc (a:=(0:ℝ)) (b:=R))] with x hx
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg R) hM0)).mpr
    exact (primitive_estimate (A n) x).trans (mul_le_mul (Real.sqrt_le_sqrt hx.2) (hM n)
      (norm_nonneg _) (Real.sqrt_nonneg _))
  · exact Eventually.of_forall fun x => ((primitive_at_of_weak hw x).norm.pow 2)

private theorem ballMass_shift {q : RayL2} {a b l u M : ℝ} (hm : ‖q‖ ≤ M)
    (ha : a ∈ Icc l u) (hb : b ∈ Icc l u) :
    |ballMass q b - ballMass q a| ≤ (√u*M)^2 * |b-a| := by
  have c : Continuous (fun x => ‖energyPrimitive q x‖^2) := (continuous_primitive q).norm.pow 2
  change |(∫ x in (0:ℝ)..b, ‖energyPrimitive q x‖^2) - ∫ x in (0:ℝ)..a, ‖energyPrimitive q x‖^2| ≤ _
  rw [intervalIntegral.integral_interval_sub_left (c.intervalIntegrable _ _) (c.intervalIntegrable _ _)]
  rw [← Real.norm_eq_abs]
  apply intervalIntegral.norm_integral_le_of_norm_le_const
  intro x hx
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  have hu := (uIcc_subset_Icc ha hb (uIoc_subset_uIcc hx)).2
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) ((norm_nonneg _).trans hm))).2
    ((primitive_estimate _ _).trans (mul_le_mul (Real.sqrt_le_sqrt hu) hm (norm_nonneg _) (Real.sqrt_nonneg _)))

/-- Exact normalized mass at a physical radius survives weak convergence. -/
theorem mass_level_of_weak {A : ℕ → RayL2} {q : RayL2} {w : ℕ → ℝ} {l u K : ℝ}
    (hw : WeakTo A q) (hl : 0<l) (hwindow : ∀ᶠ n in atTop, w n ∈ Icc l u)
    (hlevel : ∀ᶠ n in atTop, ballMass (A n) (w n) = K*(w n)^2) :
    ∃ r ∈ Icc l u, ballMass q r = K*r^2 := by
  obtain ⟨r,hr,j,hj,hconv⟩ := isCompact_Icc.tendsto_subseq' hwindow.frequently
  refine ⟨r,hr,?_⟩
  have hv : Tendsto (fun n => w (j n)) atTop (𝓝 r) := hconv
  have hjw : WeakTo (fun n => A (j n)) q := fun v => (hw v).comp hj.tendsto_atTop
  have fixed := massAt_lim hjw (hl.trans_le hr.1)
  obtain ⟨M,hM⟩ := energy_bounded_of_weak hw
  have err : Tendsto (fun n => ballMass (A (j n)) (w (j n)) - ballMass (A (j n)) r) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
    · filter_upwards [hj.tendsto_atTop.eventually hwindow] with n hn
      exact ballMass_shift (hM _) hr hn
    · simpa using (hv.sub (tendsto_const_nhds (x:=r))).abs.const_mul ((√u*M)^2)
  have full : Tendsto (fun n => ballMass (A (j n)) (w (j n))) atTop (𝓝 (ballMass q r)) := by
    simpa using err.add fixed
  have other : Tendsto (fun n => ballMass (A (j n)) (w (j n))) atTop (𝓝 (K*r^2)) :=
    ((hv.pow 2).const_mul K).congr' ((hj.tendsto_atTop.eventually hlevel).mono (fun _ h => h.symm))
  exact tendsto_nhds_unique full other

/-- A positive ball-mass level forces a positive point probe at some
radius no larger than the mass radius. -/
theorem probe_of_mass_level {q : RayL2} {r K : ℝ} (hr : 0<r) (hK : 0<K)
    (hlevel : ballMass q r = K*r^2) :
    ∃ x ∈ Ioc (0:ℝ) r, √K ≤ probe (energyPrimitive q) x := by
  by_contra! hn
  have bound (x : ℝ) (hx : x ∈ Icc (0:ℝ) r) : ‖energyPrimitive q x‖^2 ≤ K*x := by
    rcases eq_or_lt_of_le hx.1 with he|hp
    · subst x
      simp [energyPrimitive]
    have h := (div_lt_iff₀ (Real.sqrt_pos.mpr hp)).mp (hn x ⟨hp,hx.2⟩)
    have h' := (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg K) (Real.sqrt_nonneg x))).2 h.le
    simpa only [mul_pow,Real.sq_sqrt hK.le,Real.sq_sqrt hp.le] using h'
  have c : Continuous (fun x : ℝ => K*x) := continuous_const.mul continuous_id
  have hd (x:ℝ) : HasDerivAt (fun x : ℝ => K*x^2/2) (K*x) x := by
    apply ((((hasDerivAt_id x).pow 2).const_mul K).div_const 2).congr_deriv
    dsimp
    ring
  have est := intervalIntegral.integral_mono_on (μ:=volume) hr.le
    (((continuous_primitive q).norm.pow 2).intervalIntegrable _ _) (c.intervalIntegrable _ _) bound
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x) (c.intervalIntegrable _ _)] at est
  change (∫ x in (0:ℝ)..r, ‖energyPrimitive q x‖^2) = K*r^2 at hlevel
  change (∫ x in (0:ℝ)..r, ‖energyPrimitive q x‖^2) ≤ _ at est
  rw [hlevel] at est
  nlinarith [mul_pos hK (sq_pos_of_pos hr)]

/-- The canonical radial solution has a point value of order at least the
inverse square root of its mass radius. No continuity at the origin is needed. -/
theorem ray_amplitude_of_mass_level {q : RayL2} {r K : ℝ} (hr : 0<r) (hK : 0<K)
    (hlevel : ballMass q r = K*r^2) :
    ∃ x ∈ Ioc (0:ℝ) r, √K / √r ≤ ‖rayField q x‖ := by
  obtain ⟨x,hx,hp⟩ := probe_of_mass_level hr hK hlevel
  refine ⟨x,hx,?_⟩
  have hsx := Real.sqrt_pos.mpr hx.1
  have hsr := Real.sqrt_pos.mpr hr
  have h := (le_div_iff₀ hsx).mp hp
  rw [rayField,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hx.1]
  apply (div_le_div_iff₀ hsr hx.1).2
  calc
    √K * x = (√K*√x)*√x := by rw [mul_assoc,←sq,Real.sq_sqrt hx.1.le]
    _ ≤ ‖energyPrimitive q x‖*√x := mul_le_mul_of_nonneg_right h hsx.le
    _ ≤ ‖energyPrimitive q x‖*√r := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hx.2) (norm_nonneg _)

theorem no_strong_trace_of_mass_radius {Q : ℝ → RayL2} {ρ : ℝ → ℝ} {T K : ℝ}
    (hK : 0<K) (hpos : ∀ᶠ t in 𝓝[<] T, 0<ρ t) (hlen : Tendsto ρ (𝓝[<] T) (𝓝 0))
    (hM : ∀ᶠ t in 𝓝[<] T, ballMass (Q t) (ρ t)=K*(ρ t)^2) :
    ∀ z : RayL2, ¬Tendsto Q (𝓝[<] T) (𝓝 z) := by
  classical
  let x := fun t => if h : ∃ r ∈ Ioc (0:ℝ) (ρ t), √K ≤ probe (energyPrimitive (Q t)) r then h.choose else 0
  have good : ∀ᶠ t in 𝓝[<] T, x t ∈ Ioc (0:ℝ) (ρ t) ∧ √K ≤ probe (energyPrimitive (Q t)) (x t) := by
    filter_upwards [hpos,hM] with t ht hm
    have h := probe_of_mass_level ht hK hm
    simpa only [x,dite_eq_left h] using h.choose_spec
  have hx := squeeze_zero' (good.mono (fun _ h => h.1.1.le)) (good.mono (fun _ h => h.1.2)) hlen
  intro z hz
  have vanish := shrinking_probe_of_strong_limit hz hx (good.mono (fun _ h => h.1.1))
  have bad : √K ≤ 0 := le_of_tendsto_of_tendsto tendsto_const_nhds vanish (good.mono (fun _ h => h.2))
  exact (not_le_of_gt (Real.sqrt_pos.mpr hK)) bad

#print axioms ballMass_eq_setIntegral
#print axioms massAt_lim
#print axioms mass_level_of_weak
#print axioms probe_of_mass_level
#print axioms ray_amplitude_of_mass_level
#print axioms no_strong_trace_of_mass_radius
end HBL.TypeIIDynamicSelection.MassRadiusLimit
