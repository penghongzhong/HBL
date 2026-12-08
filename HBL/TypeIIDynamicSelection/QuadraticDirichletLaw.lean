import HBL.TypeIIDynamicSelection.QuadraticOriginCutoff
import HBL.TypeIIDynamicSelection.QuadraticWeakEnergyClosure

/-! The original radial Hartree weak law extends to compact tests with zero
trace at the origin. The same positive-ray energy solution occurs on both sides. -/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology InnerProductSpace ContDiff
namespace HBL.TypeIIDynamicSelection.QuadraticDirichletLaw
open HBL.Modulation.AffineTail HBL.Modulation.Monopole
open TerminalMassRigidity QuadraticTypeII QuadraticWeakLimit RadialWeakNonlinearity QuadraticOriginCutoff

private abbrev N (q : RayL2) := complexRadialHartreeNonlinearity (rayField q)
private def value (φ : ℝ → ℝ) (q : RayL2) (r : ℝ) := energyPrimitive q r * (φ r : ℂ)
private def rhs (φ : ℝ → ℝ) (q : RayL2) (r : ℝ) :=
  energyPrimitive q r * ((deriv (deriv φ) r : ℝ) : ℂ) + (r:ℂ)*N q r*(φ r : ℂ)
private def integralRow (j : Bool) (R : ℝ) (φ : ℝ → ℝ) (q : RayL2) : ℂ :=
  ∫ r in Ioc 0 R, (if j then rhs else value) φ q r

private theorem measurable_row (j : Bool) (q : RayL2) {φ : ℝ → ℝ} (h : ContDiff ℝ ∞ φ) :
    Measurable ((if j then rhs else value) φ q) := by
  have v := (continuous_primitive q).measurable
  have d := (contDiff_infty_iff_deriv.mp h).2.continuous_deriv (by simp)
  cases j
  · exact v.mul (Complex.continuous_ofReal.comp h.continuous).measurable
  · exact (v.mul (Complex.continuous_ofReal.comp d).measurable).add
      ((Complex.continuous_ofReal.measurable.mul (measurable_nonlinearity q)).mul
        (Complex.continuous_ofReal.comp h.continuous).measurable)

private def K (M : ℝ) := |2*Real.pi*hartreeKappa| *M^7*rowMass
private theorem source_est {q : RayL2} {M r : ℝ} (hm : ‖q‖≤M) (hr : 0<r) :
    r^2*‖N q r‖ ≤ K M / Real.sqrt r := by
  have h := mul_le_mul_of_nonneg_left (nonlinearity_bound hm hr) (sq_nonneg r)
  apply h.trans_eq
  unfold K
  have hp := Real.sqrt_pos.mpr hr
  have e := Real.sq_sqrt hr.le
  field_simp
  rw [e]
  ring

private theorem dom {q : RayL2} {M r R B : ℝ} {φ : ℝ → ℝ} (hm : ‖q‖≤M)
    (hr : r ∈ Ioc 0 R) (hB : 0≤B) (hφ : |φ r| ≤ B*r)
    (hd : |r*deriv (deriv φ) r| ≤ B) (j : Bool) :
    ‖(if j then rhs else value) φ q r‖ ≤ (M*B*(R^2+1)+K M*B)/Real.sqrt r := by
  have hM := (norm_nonneg q).trans hm
  have hrp := hr.1
  have hh := Real.sq_sqrt hrp.le
  have hp := Real.sqrt_pos.mpr hrp
  have hK : 0≤K M := by unfold K; positivity [rowMass_nonneg]
  have F := (primitive_estimate q r).trans (mul_le_mul_of_nonneg_left hm hp.le)
  have dφ : |deriv (deriv φ) r| ≤ B/r := by
    rw [abs_mul,abs_of_pos hrp] at hd
    exact (le_div_iff₀ hrp).mpr (by linarith)
  have l : ‖energyPrimitive q r * ((deriv (deriv φ) r : ℝ):ℂ)‖ ≤ M*B/Real.sqrt r := by
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
    apply (mul_le_mul F dφ (abs_nonneg _) (by positivity)).trans_eq
    field_simp
    linear_combination M*B*hh
  have s : ‖(r:ℂ)*N q r*(φ r : ℂ)‖ ≤ K M*B/Real.sqrt r := by
    rw [norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos hrp]
    apply (mul_le_mul_of_nonneg_left hφ (mul_nonneg hrp.le (norm_nonneg _))).trans
    calc
      _ = (r^2*‖N q r‖)*B := by ring
      _ ≤ (K M/Real.sqrt r)*B := mul_le_mul_of_nonneg_right (source_est hm hrp) hB
      _ = _ := by ring
  cases j
  · change ‖energyPrimitive q r*(φ r : ℂ)‖ ≤ _
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
    apply (mul_le_mul F hφ (abs_nonneg _) (by positivity)).trans
    apply (le_div_iff₀ hp).mpr
    calc
      _ = M*B*r^2 := by linear_combination (M*B*r)*hh
      _ ≤ M*B*R^2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hrp.le hr.2 2) (by positivity)
      _ ≤ _ := by nlinarith [mul_nonneg hK hB,mul_nonneg hM hB]
  · apply (norm_add_le _ _).trans (le_trans (add_le_add l s) ?_)
    rw [← add_div]
    exact div_le_div_of_nonneg_right (by nlinarith [mul_nonneg (mul_nonneg hM hB) (sq_nonneg R)]) hp.le

private theorem joint_integrals {R : ℝ} (hR : 0<R) {φ : ℝ → ℝ}
    (hs : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (h0 : φ 0=0)
    {q : ℕ → RayL2} {z : RayL2} (hw : ∀ w : RayL2, Tendsto (fun n => ⟪w,q n⟫_ℂ) atTop (𝓝 ⟪w,z⟫_ℂ))
    {k : ℕ → ℕ} (hk : Tendsto k atTop atTop) (j : Bool) :
    Tendsto (fun n => integralRow j R (truncated (k n) φ) (q n)) atTop (𝓝 (integralRow j R φ z)) := by
  obtain ⟨M,hM⟩ := energy_bounded_of_weak hw
  obtain ⟨B,hB,bd⟩ := jet_bound hs h0 hR.le
  let D := M*B*(R^2+1)+K M*B
  have iw : IntegrableOn (fun r : ℝ => D/Real.sqrt r) (Ioc 0 R) := by
    have i := (intervalIntegral.integrableOn_Ioo_rpow_iff (s:=-(1/2:ℝ)) hR).mpr (by norm_num)
    apply ((integrableOn_Ioc_iff_integrableOn_Ioo (by finiteness)).mpr i).const_mul D |>.congr
    filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioc (a:=(0:ℝ)) (b:=R))] with r hr
    simp [Real.rpow_neg hr.1.le,Real.sqrt_eq_rpow,div_eq_mul_inv]
  apply tendsto_integral_of_dominated_convergence (fun r => D/Real.sqrt r)
  · intro n; exact (measurable_row _ _ (admissible (k n) hs hc).1).aestronglyMeasurable
  · exact iw
  · intro n
    filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioc (a:=(0:ℝ)) (b:=R))] with r hr
    exact dom (hM n) hr hB (bd (k n) r hr).1 (bd (k n) r hr).2 j
  · filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioc (a:=(0:ℝ)) (b:=R))] with r hr
    have hφ := hk.eventually (eventually_agrees hr.1 φ)
    have hF := primitive_at_of_weak hw r
    have hN := nonlinearity_at_of_weak hw hr.1
    cases j
    · apply (hF.mul_const _).congr'
      filter_upwards [hφ] with n hn
      simp [value,hn.eq_of_nhds]
    · apply ((hF.mul_const _).add ((hN.const_mul _).mul_const _)).congr'
      filter_upwards [hφ] with n hn
      simp [rhs,hn.eq_of_nhds,hn.deriv.deriv_eq]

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


private theorem row_full (j : Bool) (R : ℝ) {φ : ℝ → ℝ}
    (hs : tsupport φ ⊆ Iic R) (q : RayL2) :
    integralRow j R φ q = ∫r, (if j then rhs else value) φ q r := by
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro r hr
  by_cases hp : 0<r
  · have hn : r ∉ tsupport φ := fun h => hr ⟨hp,hs h⟩
    have h0 : φ r=0 := image_eq_zero_of_notMem_tsupport hn
    have h₂ : deriv (deriv φ) r=0 := by
      by_contra h'
      exact hn (tsupport_deriv_subset (support_deriv_subset h'))
    cases j <;> simp [rhs,value,h0,h₂]
  · have hz : energyPrimitive q r=0 := by simp [energyPrimitive,Ioc_eq_empty_of_le (le_of_not_gt hp)]
    cases j <;> simp [value,rhs,hz,N,complexRadialHartreeNonlinearity,rayField]

/-- The zero Dirichlet trace suffices. No vanishing derivative at zero,
boundary condition on the Hartree forcing or cutoff-error hypothesis is assumed. -/
theorem zero_trace_test {Q : ℝ → RayL2} {t₀ T : ℝ} (hsol : satisfiesHartree Q t₀ T)
    (hw : ∀ w : RayL2, ContinuousOn (fun t => ⟪w,Q t⟫_ℂ) (Ioo t₀ T))
    (φ : ℝ → ℝ) (hs : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (h0 : φ 0=0)
    {t : ℝ} (ht : t ∈ Ioo t₀ T) :
    HasDerivAt (fun u => testedField φ (Q u)) (testedRHS φ (Q t)) t := by
  obtain ⟨R,hR⟩ := hc.bddAbove
  let S := max R 1
  have sp : 0<S := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have inc : tsupport φ ⊆ Iic S := fun x hx => (hR hx).trans (le_max_left _ _)
  have cutinc (n : ℕ) : tsupport (truncated n φ) ⊆ Iic S := tsupport_mul_subset_right.trans inc
  have wh {x : ℝ} (hx : x ∈ Ioo t₀ T) {y : ℕ → ℝ} (hy : Tendsto y atTop (𝓝 x)) (w : RayL2) :
      Tendsto (fun n => ⟪w,Q (y n)⟫_ℂ) atTop (𝓝 ⟪w,Q x⟫_ℂ) :=
    ((hw w).continuousAt (isOpen_Ioo.mem_nhds hx)).tendsto.comp hy
  have rv (ψ : ℝ → ℝ) (hψ : tsupport ψ ⊆ Iic S) (q : RayL2) :
      testedField ψ q = integralRow false S ψ q := (row_full false S hψ q).symm
  have rd (ψ : ℝ → ℝ) (hψ : tsupport ψ ⊆ Iic S) (q : RayL2) :
      testedRHS ψ q = Complex.I*integralRow true S ψ q := by rw [row_full true S hψ]; rfl
  have joint {x : ℝ} (hx : x ∈ Ioo t₀ T) {k : ℕ → ℕ} {y : ℕ → ℝ}
      (hk : Tendsto k atTop atTop) (hy : Tendsto y atTop (𝓝 x)) :
      Tendsto (fun n => testedRHS (truncated (k n) φ) (Q (y n))) atTop (𝓝 (testedRHS φ (Q x))) := by
    simp_rw [rd φ inc,rd _ (cutinc _)]
    exact (joint_integrals sp hs hc h0 (wh hx hy) hk true).const_mul _
  have both : Tendsto (fun p : ℕ × ℝ => testedRHS (truncated p.1 φ) (Q p.2)) (atTop ×ˢ 𝓝 t)
      (𝓝 (testedRHS φ (Q t))) := by
    apply tendsto_iff_seq_tendsto.mpr
    intro u hu
    exact joint ht (tendsto_prod_iff'.mp hu).1 (tendsto_prod_iff'.mp hu).2
  apply hasDerivAt_of_tendstoUniformlyOnFilter (f:=fun n u => testedField (truncated n φ) (Q u))
    (g:=fun u => testedField φ (Q u))
    (uniform_of_joint (g:=fun x => testedRHS φ (Q x)) (F:=fun n x => testedRHS (truncated n φ) (Q x)) both (by
      filter_upwards [isOpen_Ioo.mem_nhds ht] with x hx using joint hx tendsto_id tendsto_const_nhds))
  · apply eventually_prod_iff.mpr
    refine ⟨fun _ => True,Eventually.of_forall (fun _ => trivial),fun x => x ∈ Ioo t₀ T,
      isOpen_Ioo.mem_nhds ht,?_⟩
    intro n _ x hx
    obtain ⟨a,b,c⟩ := admissible n hs hc
    exact hsol x hx _ a b c
  · filter_upwards [isOpen_Ioo.mem_nhds ht] with x hx
    simp_rw [rv φ inc,rv _ (cutinc _)]
    exact joint_integrals sp hs hc h0 (wh hx tendsto_const_nhds) tendsto_id false

#print axioms zero_trace_test
end HBL.TypeIIDynamicSelection.QuadraticDirichletLaw
