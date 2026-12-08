import HBL.TypeIIDynamicSelection.QuadraticTypeIIGoal
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.Analysis.Normed.Operator.BanachSteinhaus
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic

/-! Passage to the actual positive-ray weak law on increasing finite intervals.
A test is evaluated on the same physical primitive and nonlinearity as in
`satisfiesHartree`.  No regularity of the unknown limiting time derivative is
assumed. -/
noncomputable section
open Set MeasureTheory Filter
open scoped Topology InnerProductSpace ENNReal ContDiff
namespace HBL.TypeIIDynamicSelection.QuadraticWeakLimit
open HBL.TypeIIDynamicSelection.TerminalMassRigidity
open HBL.TypeIIDynamicSelection.QuadraticTypeII
open HBL.Modulation.Monopole

def testedField (φ : ℝ → ℝ) (q : RayL2) : ℂ :=
  ∫ r, energyPrimitive q r * (φ r : ℂ)

def testedRHS (φ : ℝ → ℝ) (q : RayL2) : ℂ :=
  Complex.I * ∫ r, energyPrimitive q r * ((deriv (deriv φ) r : ℝ) : ℂ) +
    (r : ℂ) * complexRadialHartreeNonlinearity (rayField q) r * (φ r : ℂ)

private def box (r : ℝ) : RayL2 :=
  indicatorConstLp 2 (s := Ioc (0:ℝ) r) measurableSet_Ioc
    (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top) (1:ℂ)

private theorem box_pair (q : RayL2) (r : ℝ) :
    ⟪box r,q⟫_ℂ = energyPrimitive q r :=
  L2.inner_indicatorConstLp_one measurableSet_Ioc _ _

theorem primitive_estimate (q : RayL2) (r : ℝ) :
    ‖energyPrimitive q r‖ ≤ Real.sqrt r * ‖q‖ := by
  by_cases hr : 0 ≤ r
  · have hbox : ‖box r‖ = Real.sqrt r := by
      unfold box
      rw [norm_indicatorConstLp (by norm_num) (by norm_num), measureReal_def, Real.volume_Ioc]
      simp [Real.sqrt_eq_rpow, ENNReal.toReal_ofReal hr]
    rw [← box_pair, ← hbox]
    exact norm_inner_le_norm _ _
  · simp [energyPrimitive, Ioc_eq_empty_of_le (le_of_not_ge hr), Real.sqrt_eq_zero_of_nonpos (le_of_not_ge hr)]

theorem continuous_primitive (q : RayL2) : Continuous (energyPrimitive q) := by
  have hI : ∀ a b : ℝ, IntervalIntegrable (fun r => q r) volume a b := by
    intro a b
    exact (((Lp.memLp q).locallyIntegrable (by norm_num)).integrableOn_isCompact isCompact_uIcc).intervalIntegrable
  have hc := (intervalIntegral.continuous_primitive hI 0).comp
    (continuous_const.max continuous_id : Continuous (fun x : ℝ => max 0 x))
  convert hc using 1
  funext r
  by_cases hr : 0 ≤ r
  · simp only [Function.comp_apply, max_eq_right hr, intervalIntegral.integral_of_le hr, energyPrimitive]
  · simp [energyPrimitive, Function.comp_apply, max_eq_left (le_of_not_ge hr), Ioc_eq_empty_of_le (le_of_not_ge hr)]

/-- Banach--Steinhaus derives the energy bound along each weakly convergent sequence. -/
theorem energy_bounded_of_weak {q : ℕ → RayL2} {z : RayL2}
    (hw : ∀ w : RayL2, Tendsto (fun n => ⟪w, q n⟫_ℂ) atTop (𝓝 ⟪w,z⟫_ℂ)) :
    ∃ M : ℝ, ∀ n, ‖q n‖ ≤ M := by
  have hp (w : RayL2) : ∃ M : ℝ, ∀ n, ‖innerSL ℂ (q n) w‖ ≤ M := by
    obtain ⟨M,hM⟩ := (hw w).norm.bddAbove_range
    refine ⟨M, fun n => ?_⟩
    rw [innerSL_apply_apply, norm_inner_symm]
    exact hM (mem_range_self n)
  simpa only [innerSL_apply_norm] using banach_steinhaus (g := fun n => innerSL ℂ (q n)) hp

theorem primitive_at_of_weak {q : ℕ → RayL2} {z : RayL2}
    (hw : ∀ w : RayL2, Tendsto (fun n => ⟪w, q n⟫_ℂ) atTop (𝓝 ⟪w,z⟫_ℂ))
    (r : ℝ) : Tendsto (fun n => energyPrimitive (q n) r) atTop (𝓝 (energyPrimitive z r)) := by
  simpa only [box_pair] using hw (box r)

/-- Weak radial energy convergence passes to the tested physical primitive.
The bound needed for dominated convergence follows from weak convergence. -/
theorem testedField_of_weak_energy {q : ℕ → RayL2} {z : RayL2}
    (hw : ∀ w : RayL2, Tendsto (fun n => ⟪w, q n⟫_ℂ) atTop (𝓝 ⟪w,z⟫_ℂ))
    (φ : ℝ → ℝ) (hc : Continuous φ) (hs : HasCompactSupport φ) :
    Tendsto (fun n => testedField φ (q n)) atTop (𝓝 (testedField φ z)) := by
  obtain ⟨M,hen⟩ := energy_bounded_of_weak hw
  let B := fun r : ℝ => (Real.sqrt r * M) * ‖φ r‖
  apply tendsto_integral_of_dominated_convergence B
  · intro n
    exact ((continuous_primitive (q n)).mul (Complex.continuous_ofReal.comp hc)).aestronglyMeasurable
  · apply Continuous.integrable_of_hasCompactSupport
    · exact (Real.continuous_sqrt.mul continuous_const).mul hc.norm
    · exact hs.norm.mul_left
  · intro n
    apply Eventually.of_forall
    intro r
    rw [norm_mul, Complex.norm_real]
    exact mul_le_mul_of_nonneg_right ((primitive_estimate (q n) r).trans
      (mul_le_mul_of_nonneg_left (hen n) (Real.sqrt_nonneg _))) (norm_nonneg _)
  · apply Eventually.of_forall
    intro r
    exact (primitive_at_of_weak hw r).mul_const _

private theorem uniform_of_joint {F : ℕ → ℝ → ℂ} {g : ℝ → ℂ} {x : ℝ}
    (h : Tendsto (fun p : ℕ × ℝ => F p.1 p.2) (atTop ×ˢ 𝓝 x) (𝓝 (g x)))
    (hp : ∀ᶠ y in 𝓝 x, Tendsto (fun n => F n y) atTop (𝓝 (g y))) :
    TendstoUniformlyOnFilter F g atTop (𝓝 x) := by
  rw [Metric.tendstoUniformlyOnFilter_iff]
  intro ε hε
  have half := (Metric.tendsto_nhds.mp h) (ε/3) (by positivity)
  obtain ⟨P, hP, V, hV, hcell⟩ := eventually_prod_iff.mp half
  apply eventually_prod_iff.mpr
  refine ⟨P,hP,fun y => V y ∧ Tendsto (fun n => F n y) atTop (𝓝 (g y)), hV.and hp, ?_⟩
  intro n hn y hy
  have hclose : dist (g y) (g x) ≤ ε/3 :=
    le_of_tendsto_of_tendsto (hy.2.dist tendsto_const_nhds) tendsto_const_nhds
      (hP.mono fun m hm => (hcell hm hy.1).le)
  have hnow := hcell hn hy.1
  have htri := dist_triangle (g y) (g x) (F n y)
  rw [dist_comm (g x) (F n y)] at htri
  linarith

/-- Each approximant obeys the unforced physical equation up to its own terminal
time. Joint sequential convergence of its tested right-hand side is sufficient
to identify the time derivative of the limit; the limiting weak equation is a
conclusion. No terminal extension of an approximate PDE law is used. -/
theorem satisfiesHartree_of_joint_test_limits {Qn : ℕ → ℝ → RayL2} {Q : ℝ → RayL2}
    {t₀ T : ℝ} {Tn : ℕ → ℝ} (hT : Tendsto Tn atTop (𝓝 T))
    (hsol : ∀ n, satisfiesHartree (Qn n) t₀ (Tn n))
    (hfield : ∀ t ∈ Ioo t₀ T, ∀ φ : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ →
      HasCompactSupport φ → tsupport φ ⊆ Ioi 0 →
      Tendsto (fun n => testedField φ (Qn n t)) atTop (𝓝 (testedField φ (Q t))))
    (hrhs : ∀ t ∈ Ioo t₀ T, ∀ φ : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ →
      HasCompactSupport φ → tsupport φ ⊆ Ioi 0 →
      ∀ k : ℕ → ℕ, ∀ y : ℕ → ℝ, Tendsto k atTop atTop → Tendsto y atTop (𝓝 t) →
      Tendsto (fun n => testedRHS φ (Qn (k n) (y n))) atTop (𝓝 (testedRHS φ (Q t)))) :
    satisfiesHartree Q t₀ T := by
  intro t ht φ hφ hc hs
  let F := fun n y => testedField φ (Qn n y)
  let f := fun y => testedField φ (Q y)
  let G := fun n y => testedRHS φ (Qn n y)
  let g := fun y => testedRHS φ (Q y)
  have hJG : Tendsto (fun p : ℕ × ℝ => G p.1 p.2) (atTop ×ˢ 𝓝 t) (𝓝 (g t)) := by
    apply tendsto_iff_seq_tendsto.mpr
    intro u hu
    have hpair := tendsto_prod_iff'.mp hu
    exact hrhs t ht φ hφ hc hs _ _ hpair.1 hpair.2
  have hpG : ∀ᶠ y in 𝓝 t, Tendsto (fun n => G n y) atTop (𝓝 (g y)) := by
    filter_upwards [isOpen_Ioo.mem_nhds ht] with y hy
    exact hrhs y hy φ hφ hc hs id (fun _ => y) tendsto_id tendsto_const_nhds
  apply hasDerivAt_of_tendstoUniformlyOnFilter (f := F) (g := f)
    (uniform_of_joint hJG hpG)
  · obtain ⟨b,htb,hbT⟩ := exists_between ht.2
    have hends : ∀ᶠ n in atTop, b < Tn n := hT.eventually (lt_mem_nhds hbT)
    exact eventually_prod_iff.mpr ⟨_, hends, fun y => y ∈ Ioo t₀ b,
      isOpen_Ioo.mem_nhds ⟨ht.1,htb⟩, fun {n} hn y hy =>
        hsol n y ⟨hy.1,hy.2.trans hn⟩ φ hφ hc hs⟩
  · filter_upwards [isOpen_Ioo.mem_nhds ht] with y hy
    exact hfield y hy φ hφ hc hs

#print axioms primitive_estimate
#print axioms continuous_primitive
#print axioms primitive_at_of_weak
#print axioms energy_bounded_of_weak
#print axioms testedField_of_weak_energy
#print axioms satisfiesHartree_of_joint_test_limits
end HBL.TypeIIDynamicSelection.QuadraticWeakLimit
