import HBL.TypeIIDynamicSelection.QuadraticGalerkinTests

/-! Uniform testing error on fixed annuli for spectral Galerkin trajectories.
There is no frequency-uniform time derivative assumption. -/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology InnerProductSpace ENNReal ContDiff
namespace HBL.TypeIIDynamicSelection.QuadraticGalerkinDefect
open HBL.Modulation.AffineTail HBL.Modulation.Monopole
open TerminalMassRigidity QuadraticTypeII QuadraticWeakLimit RadialWeakNonlinearity QuadraticGalerkinTests
private abbrev N (q : RayL2) := complexRadialHartreeNonlinearity (rayField q)
private def fieldBound (k : ℕ) (M : ℝ) := Real.sqrt (upper k)*M
private def forceBound (k : ℕ) (M : ℝ) :=
  (|2*Real.pi*hartreeKappa| *M^4*rowMass/lower k)*(M/Real.sqrt (lower k))^3
private def cap (k : ℕ) (M : ℝ) := fieldBound k M + upper k * forceBound k M
def cost (k : ℕ) (M : ℝ) := cap k M * volume.real (QuadraticGalerkinTests.window k)
private theorem up_pos (k : ℕ) : 0 < upper k := by unfold upper; positivity
theorem cost_nonneg (k : ℕ) {M : ℝ} (h : 0≤M) : 0≤cost k M := by
  have lo := lower_pos k
  have hi := up_pos k
  have c := rowMass_nonneg
  unfold cost cap fieldBound forceBound
  positivity

private theorem size {q : RayL2} {M r : ℝ} {k : ℕ} (hm : ‖q‖≤M) (hr : r∈QuadraticGalerkinTests.window k) :
    ‖energyPrimitive q r‖ ≤ fieldBound k M ∧ ‖(r:ℂ)*N q r‖ ≤ upper k*forceBound k M := by
  have hp := (lower_pos k).trans_le hr.1
  have hM := (norm_nonneg q).trans hm
  have lk := lower_pos k
  have c := rowMass_nonneg
  refine ⟨(primitive_estimate _ _).trans (mul_le_mul (Real.sqrt_le_sqrt hr.2) hm (norm_nonneg _) (Real.sqrt_nonneg _)),?_⟩
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp]
  apply mul_le_mul hr.2 _ (norm_nonneg _) (up_pos k).le
  apply (nonlinearity_bound hm hp).trans
  unfold forceBound
  gcongr
  · exact hr.1
  · exact hr.1

private abbrev v (φ : ℝ → ℝ) (q : RayL2) (r : ℝ) := energyPrimitive q r*(φ r:ℂ)
private abbrev f (φ : ℝ → ℝ) (q : RayL2) (r : ℝ) := energyPrimitive q r*((deriv (deriv φ) r : ℝ):ℂ) +
    ((r:ℂ)*N q r)*(φ r:ℂ)
private def row (j : Bool) (φ : ℝ → ℝ) (q : RayL2) := if j then f φ q else v φ q
private theorem row_meas (j : Bool) {φ : ℝ → ℝ} (ht : Test φ) (q : RayL2) :
    Measurable (row j φ q) := by
  have h := (continuous_primitive q).measurable
  have v0 := (Complex.continuous_ofReal.comp ht.1.continuous).measurable
  have d2 := ((contDiff_infty_iff_deriv.mp ht.1).2.continuous_deriv (by simp))
  cases j
  · exact h.mul v0
  · exact (h.mul (Complex.continuous_ofReal.comp d2).measurable).add
       ((Complex.continuous_ofReal.measurable.mul (measurable_nonlinearity q)).mul v0)

private theorem diff_row (j : Bool) {φ ψ : ℝ → ℝ} {k : ℕ} {M ε r : ℝ} {q : RayL2}
    (hm : ‖q‖≤M) (hr : r∈QuadraticGalerkinTests.window k) (hε : 0≤ε)
    (h : |φ r-ψ r|≤ε ∧ |deriv (deriv φ) r-deriv (deriv ψ) r|≤ε) :
    ‖row j φ q r-row j ψ q r‖ ≤ cap k M*ε := by
  have ⟨hF,hN⟩ := size hm hr
  have mF := (norm_nonneg _).trans hF
  have mN := (norm_nonneg _).trans hN
  have cast (a b : ℝ) : ‖(a:ℂ)-(b:ℂ)‖=|a-b| := by rw [← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
  cases j
  · simp only [row,Bool.false_eq_true,ite_false,v,← mul_sub,norm_mul,cast]
    exact (mul_le_mul hF h.1 (abs_nonneg _) mF).trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right mN) hε)
  · simp only [row,ite_true,f]
    rw [add_sub_add_comm,←mul_sub,←mul_sub]
    apply (norm_add_le _ _).trans
    rw [norm_mul,norm_mul,cast,cast]
    exact (add_le_add (mul_le_mul hF h.2 (abs_nonneg _) mF) (mul_le_mul hN h.1 (abs_nonneg _) mN)).trans_eq
      (add_mul ..).symm

private theorem row_support (j : Bool) {φ : ℝ → ℝ} {k : ℕ} (hs : tsupport φ ⊆ QuadraticGalerkinTests.window k)
    (q : RayL2) {r : ℝ} (hr : r ∉ QuadraticGalerkinTests.window k) : row j φ q r=0 := by
  have h : r ∉ tsupport φ := fun hx => hr (hs hx)
  have h0 := image_eq_zero_of_notMem_tsupport h
  have h2 : deriv (deriv φ) r=0 := by
    by_contra hh
    exact h (tsupport_deriv_subset (support_deriv_subset hh))
  cases j <;> simp [row,f,v,h0,h2]

private theorem int_row (j : Bool) {φ : ℝ → ℝ} {k : ℕ} (ht : Test φ)
    (hs : tsupport φ ⊆ QuadraticGalerkinTests.window k) (q : RayL2) : Integrable (row j φ q) := by
  have hc := (contDiff_infty_iff_deriv.mp ht.1).2.continuous_deriv (by simp)
  obtain ⟨C,hC⟩ := (isCompact_Icc.image_of_continuousOn
    (ht.1.continuous.abs.add hc.abs).continuousOn : IsCompact ((fun r => |φ r|+|deriv (deriv φ) r|) '' QuadraticGalerkinTests.window k)).bddAbove
  let K := max 0 C
  have hK : 0≤K := le_max_left _ _
  have pw (r : ℝ) (hr : r ∈ QuadraticGalerkinTests.window k) :
      ‖row j φ q r‖ ≤ cap k ‖q‖*K := by
    have b := hC (mem_image_of_mem _ hr)
    change |φ r|+|deriv (deriv φ) r|≤C at b
    have h := diff_row (φ:=φ) (ψ:=0) (q:=q) j le_rfl hr hK (by
      simp only [Pi.zero_apply,sub_zero,deriv_zero]
      have lb := le_max_right 0 C
      exact ⟨by linarith [abs_nonneg (deriv (deriv φ) r)],by linarith [abs_nonneg (φ r)]⟩)
    cases j <;> simpa [row,v,f] using h
  have : IsFiniteMeasure (volume.restrict (QuadraticGalerkinTests.window k)) := ⟨by simp [QuadraticGalerkinTests.window]⟩
  apply ((integrable_indicator_iff (μ:=volume) (s:=QuadraticGalerkinTests.window k) measurableSet_Icc).2
    (show IntegrableOn (row j φ q) (QuadraticGalerkinTests.window k) from
      (integrable_const (cap k ‖q‖*K)).mono' (row_meas j ht q).aestronglyMeasurable
        ((ae_restrict_mem measurableSet_Icc).mono pw))).congr
  exact Eventually.of_forall fun r => by
    by_cases hr : r∈QuadraticGalerkinTests.window k
    · exact indicator_of_mem hr _
    · simp [indicator_of_notMem hr,row_support j hs q hr]

theorem integrable_rhs_row {φ : ℝ → ℝ} (ht : Test φ) (q : RayL2) :
    Integrable (fun r => energyPrimitive q r*((deriv (deriv φ) r:ℝ):ℂ) +
      ((r:ℂ)*complexRadialHartreeNonlinearity (rayField q) r)*(φ r:ℂ)) := by
  obtain ⟨k,hk⟩ := test_window ht
  exact int_row true ht hk q

private theorem integrated_difference (j : Bool) {φ ψ : ℝ → ℝ} {k : ℕ} {M ε : ℝ} {q : RayL2}
    (hm : ‖q‖≤M) (hε : 0≤ε) (ht : Test φ) (hs : Test ψ)
    (hf : tsupport φ ⊆ QuadraticGalerkinTests.window k) (hg : tsupport ψ ⊆ QuadraticGalerkinTests.window k)
    (near : ∀ r∈QuadraticGalerkinTests.window k, |φ r-ψ r|≤ε ∧ |deriv (deriv φ) r-deriv (deriv ψ) r|≤ε) :
    ‖(∫ r, row j φ q r)-(∫ r, row j ψ q r)‖ ≤ cost k M*ε := by
  rw [←integral_sub (int_row j ht hf q) (int_row j hs hg q)]
  have eq : (∫ r in QuadraticGalerkinTests.window k, row j φ q r-row j ψ q r) = ∫ r, row j φ q r-row j ψ q r :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun r hr => by simp [row_support j hf q hr,row_support j hg q hr]
  rw [←eq]
  exact (norm_setIntegral_le_of_norm_le_const isCompact_Icc.measure_lt_top
    (fun r hr => diff_row j hm hr hε (near r hr))).trans_eq (by unfold cost QuadraticGalerkinTests.window; ring)

theorem tested_difference {φ ψ : ℝ → ℝ} {k : ℕ} {M ε : ℝ} {q : RayL2}
    (hm : ‖q‖≤M) (hε : 0≤ε) (ht : Test φ) (hs : Test ψ)
    (hf : tsupport φ ⊆ QuadraticGalerkinTests.window k) (hg : tsupport ψ ⊆ QuadraticGalerkinTests.window k)
    (near : ∀ r∈QuadraticGalerkinTests.window k, |φ r-ψ r|≤ε ∧ |deriv (deriv φ) r-deriv (deriv ψ) r|≤ε) :
    ‖testedField φ q-testedField ψ q‖ ≤ cost k M*ε ∧
    ‖testedRHS φ q-testedRHS ψ q‖ ≤ cost k M*ε := by
  refine ⟨integrated_difference false hm hε ht hs hf hg near,?_⟩
  rw [testedRHS,testedRHS,←mul_sub,norm_mul,Complex.norm_I,one_mul]
  exact integrated_difference true hm hε ht hs hf hg near

private theorem comb_deriv {ι : Type*} [Fintype ι] (c : ι → ℝ) (b : ι → ℝ → ℝ)
    (hb : ∀ i, Differentiable ℝ (b i)) :
    deriv (fun r => ∑ i, c i*b i r) = fun r => ∑ i, c i*deriv (b i) r := by
  funext r
  exact (HasDerivAt.fun_sum (u:=Finset.univ) (fun i _ => ((hb i r).hasDerivAt.const_mul (c i)))).deriv

/-- Linearity is proved for the actual weak kinetic and original Hartree
rows. In particular no time derivative of a projected test is required. -/
theorem tested_combination {ι : Type*} [Fintype ι] (c : ι → ℝ) (b : ι → ℝ → ℝ) (hb : ∀i, Test (b i))
    (q : RayL2) :
    testedField (fun r => ∑ i, c i*b i r) q = ∑ i, (c i:ℂ)*testedField (b i) q ∧
    testedRHS (fun r => ∑ i, c i*b i r) q = ∑ i, (c i:ℂ)*testedRHS (b i) q := by
  classical
  let φ := fun r => ∑ i, c i*b i r
  have d := comb_deriv c b (fun i => (hb i).1.differentiable (by simp))
  have dd : deriv (deriv φ) = fun r => ∑ i, c i*deriv (deriv (b i)) r := by
    rw [show deriv φ=_ from d]
    exact comb_deriv c (fun i => deriv (b i)) (fun i => (contDiff_infty_iff_deriv.mp (hb i).1).2.differentiable (by simp))
  have algebra (j : Bool) (r : ℝ) : row j φ q r = ∑ i, (c i : ℂ)*row j (b i) q r := by
    cases j
    · change energyPrimitive q r * ((∑ i, c i*b i r : ℝ):ℂ) = ∑ i, (c i:ℂ)*(energyPrimitive q r*(b i r:ℂ))
      push_cast; rw [Finset.mul_sum]; apply Finset.sum_congr rfl
      intro i _; ring
    · simp only [row,ite_true,f,dd,φ,Complex.ofReal_sum,Complex.ofReal_mul,Finset.mul_sum,mul_add,Finset.sum_add_distrib]
      apply congrArg₂ (·+·) <;> apply Finset.sum_congr rfl <;> intro i _ <;> ring
  have integ (j : Bool) (i : ι) : Integrable (fun r => (c i:ℂ)*row j (b i) q r) := by
    obtain ⟨k,hk⟩ := test_window (hb i)
    exact (int_row j (hb i) hk q).const_mul _
  have lin (j : Bool) : (∫r,row j φ q r) = ∑ i, (c i:ℂ)*(∫r,row j (b i) q r) := by
    simp_rw [algebra j,integral_finsetSum _ (fun i _ => integ j i),integral_const_mul]
  refine ⟨lin false,?_⟩
  change Complex.I*(∫ r,row true φ q r)=∑ i, (c i:ℂ)*(Complex.I*(∫r,row true (b i) q r))
  rw [lin,Finset.mul_sum]
  apply Finset.sum_congr rfl; intro i _; ring

theorem rhs_continuous {φ : ℝ → ℝ} (ht : Test φ) : Continuous (testedRHS φ) := by
  apply continuous_iff_seqContinuous.mpr
  intro z q hq
  apply QuadraticWeakEnergyClosure.testedRHS_of_weak_energy _ _ ht.1 ht.2.1 ht.2.2
  intro w
  exact tendsto_const_nhds.inner hq

/-- Exact equations only on each eventually retained trial test imply
uniformly vanishing increments for every compact test on every compact time
QuadraticGalerkinTests.window. The energy bound is needed only on that QuadraticGalerkinTests.window. -/
theorem consistent_of_trial_tests {Q : ℕ → ℝ → RayL2} {t₀ T : ℝ}
    (bounded : ∀ a b : ℝ, t₀<a → a<b → b<T → ∃ M : ℝ, 0≤M ∧
      ∀ᶠ n in atTop, ∀ t ∈ Icc a b, ‖Q n t‖≤M)
    (cont : ∀ a b : ℝ, t₀<a → a<b → b<T →
      ∀ᶠ n in atTop, ContinuousOn (Q n) (Icc a b))
    (law : ∀ j : ℕ, ∀ a b : ℝ, t₀<a → a<b → b<T → ∀ᶠ n in atTop,
      ∀ u ∈ Icc a b, ∀ v ∈ Icc a b,
        testedField (family j) (Q n v)-testedField (family j) (Q n u)=
          ∫ t in u..v, testedRHS (family j) (Q n t)) :
    ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ioi 0 →
    ∀ a b : ℝ, t₀<a → a<b → b<T → ∀ ε : ℝ, 0<ε → ∀ᶠ n in atTop,
      ∀ u ∈ Icc a b, ∀ v ∈ Icc a b,
        ‖testedField φ (Q n v)-testedField φ (Q n u)-(∫ t in u..v, testedRHS φ (Q n t))‖ ≤ ε := by
  intro φ hf hc hs a b ha hab hb ε he
  have hφ : Test φ := ⟨hf,hc,hs⟩
  obtain ⟨k,hk,approx⟩ := dense_tests hφ
  obtain ⟨M,hM,bound⟩ := bounded a b ha hab hb
  let C := cost k M
  have c0 : 0≤C := cost_nonneg k hM
  let η := ε/((2+(b-a))*(1+C))
  have den : 0<(2+(b-a))*(1+C) := mul_pos (by linarith) (by linarith)
  have hη : 0<η := div_pos he den
  obtain ⟨j,hj,near⟩ := approx η hη
  let ψ := family j
  have hψ : Test ψ := family_test j
  filter_upwards [bound,cont a b ha hab hb,law j a b ha hab hb] with n hB hC hL
  intro u hu v hv
  have close (t : ℝ) (h : t ∈ Icc a b) : ‖testedField φ (Q n t)-testedField ψ (Q n t)‖ ≤ C*η ∧
      ‖testedRHS φ (Q n t)-testedRHS ψ (Q n t)‖ ≤ C*η :=
    tested_difference (hB _ h) hη.le hφ hψ hk hj near
  have inc : uIcc u v ⊆ Icc a b := uIcc_subset_Icc hu hv
  have integ (θ : ℝ→ℝ) (hθ : Test θ) : IntervalIntegrable (fun t => testedRHS θ (Q n t)) volume u v :=
    ((rhs_continuous hθ).continuousOn.comp (hC.mono inc) (mapsTo_univ _ _)).intervalIntegrable
  have ir := intervalIntegral.norm_integral_le_of_norm_le_const (a:=u) (b:=v)
    (f:=fun t => testedRHS φ (Q n t)-testedRHS ψ (Q n t))
    (fun t h => (close t (inc (uIoc_subset_uIcc h))).2)
  rw [intervalIntegral.integral_sub (integ φ hφ) (integ ψ hψ)] at ir
  have length : |v-u| ≤ b-a := abs_le.mpr ⟨by linarith [hu.2,hv.1],by linarith [hv.2,hu.1]⟩
  have integral_bound := ir.trans (mul_le_mul_of_nonneg_left length (mul_nonneg c0 hη.le))
  have eq : testedField φ (Q n v)-testedField φ (Q n u)-(∫ t in u..v, testedRHS φ (Q n t)) =
      (testedField φ (Q n v)-testedField ψ (Q n v))-
      (testedField φ (Q n u)-testedField ψ (Q n u))-
      ((∫ t in u..v, testedRHS φ (Q n t))-(∫ t in u..v, testedRHS ψ (Q n t))) := by
    have e := hL u hu v hv
    change testedField ψ _-testedField ψ _=_ at e
    rw [←e]; abel
  rw [eq]
  apply (norm_sub_le _ _).trans
  apply (add_le_add (norm_sub_le _ _) integral_bound).trans
  have cη := (close v hv).1
  have cη' := (close u hu).1
  have budget : (2+(b-a))*(1+C)*η=ε := by exact mul_div_cancel₀ ε den.ne'
  nlinarith only [cη,cη',budget,hη.le,mul_nonneg (sub_nonneg.mpr hab.le) hη.le]

#print axioms tested_combination
#print axioms consistent_of_trial_tests
#print axioms tested_difference
end HBL.TypeIIDynamicSelection.QuadraticGalerkinDefect
