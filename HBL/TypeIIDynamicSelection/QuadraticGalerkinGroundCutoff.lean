import HBL.TypeIIDynamicSelection.QuadraticBubbleCoordinate
import HBL.TypeIIDynamicSelection.QuadraticGalerkinEnergyDensity
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-! The actual scaled ground state is approximated in the energy coordinate
by derivatives of smooth mass profiles supported away from both endpoints. -/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff InnerProductSpace
namespace HBL.TypeIIDynamicSelection.QuadraticGalerkinGroundCutoff
open HBL.Modulation TerminalMassRigidity QuadraticBubbleCoordinate QuadraticGalerkinTests
open QuadraticSourcePrimitive QuadraticGalerkinEnergyDensity QuadraticGalerkinFlow QuadraticGalerkinHierarchy

private def step (x : ℝ) := Real.smoothTransition (x-1)
private theorem sm : ContDiff ℝ ∞ step := Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const)
private theorem flat {y : ℝ} (hy : 2≤y) : step y=1 := Real.smoothTransition.one_of_one_le (by linarith)
private theorem tiny {y : ℝ} (hy : y≤1) : step y=0 := Real.smoothTransition.zero_of_nonpos (by linarith)
private theorem size (y : ℝ) : 0≤step y ∧ step y≤1 := ⟨Real.smoothTransition.nonneg _,Real.smoothTransition.le_one _⟩

private theorem step_bound : ∃ C : ℝ, 0≤C ∧ ∀ x≥0, |x*deriv step x|≤C := by
  obtain ⟨a,ha⟩ := isCompact_Icc (α:=ℝ) (a:=0) (b:=2) |>.exists_bound_of_continuousOn
    (continuous_id.mul (sm.continuous_deriv (by simp))).continuousOn
  refine ⟨|a|,abs_nonneg _,?_⟩
  intro x hx
  by_cases h : x≤2
  · exact (ha _ ⟨hx,h⟩).trans (le_abs_self _)
  · have eq : step =ᶠ[𝓝 x] fun _ => 1 := by
      filter_upwards [Ioi_mem_nhds (lt_of_not_ge h)] with y hy using flat hy.le
    simp [eq.deriv_eq]

private def k (n : ℕ) := (n:ℝ)+1
private theorem kp (n : ℕ) : 0<k n := by unfold k; positivity
def profile (l : ℝ) (n : ℕ) (r : ℝ) :=
  (step (k n*r)*(1-step ((k n)⁻¹*r))) * bubbleMassField l r

private theorem bubble_smooth : ContDiff ℝ ∞ bubble := by
  unfold bubble
  fun_prop (disch := first | positivity | intro x; positivity)

theorem profile_test (l : ℝ) (n : ℕ) : Test (profile l n) := by
  have hn := kp n
  have sb : tsupport (profile l n) ⊆ Icc (k n)⁻¹ (2*k n) := by
    apply closure_minimal _ isClosed_Icc
    intro r h
    constructor
    · by_contra! bad
      have b : k n*r<1 := by
        rw [mul_comm,←lt_div_iff₀ hn]
        simpa [one_div] using bad
      exact h (by simp [profile,tiny b.le])
    · by_contra! bad
      have b : 2<(k n)⁻¹*r := by simpa only [div_eq_inv_mul] using (lt_div_iff₀ hn).2 bad
      exact h (by simp [profile,flat b.le])
  refine ⟨?_,isCompact_Icc.of_isClosed_subset (isClosed_tsupport _) sb,fun r h => (inv_pos.mpr hn).trans_le (sb h).1⟩
  unfold profile bubbleMassField
  exact ((sm.comp (contDiff_const.mul contDiff_id)).mul (contDiff_const.sub (sm.comp (contDiff_const.mul contDiff_id)))).mul
    ((contDiff_id.mul contDiff_const).mul (bubble_smooth.comp (contDiff_const.mul contDiff_id)))

private theorem bubble_jet (l r : ℝ) :
    HasDerivAt (bubbleMassField l) (Real.sqrt l*(bubble (l*r))^3) r := by
  let u := Real.sqrt (1+(l*r)^2)
  have u2 : u^2 = 1+(l*r)^2 := Real.sq_sqrt (by positivity)
  have hu : u≠0 := by dsimp [u]; positivity
  have jc := (hasDerivAt_id r).const_mul l
  have js := ((jc.pow 2).const_add 1).sqrt (by change 1+(l*r)^2≠0; positivity)
  apply (((hasDerivAt_id r).mul_const (Real.sqrt l)).mul (js.inv hu)).congr_deriv
  simp only [id_eq,Nat.reduceSub,pow_one,Nat.cast_ofNat,mul_one,one_mul]
  change Real.sqrt l*u⁻¹ + r*Real.sqrt l*(-(2*(l*r)*l/(2*u))/u^2) = Real.sqrt l*(u⁻¹)^3
  field_simp
  linear_combination Real.sqrt l*u2

private theorem ground_jet {l : ℝ} (hl : 0<l) : ∀ᵐ r : ℝ, 0<r →
    ground hl r = (Real.sqrt l*(bubble (l*r))^3 : ℝ) := by
  apply (ae_restrict_iff' measurableSet_Ioi).1
  filter_upwards [primitive_jet (ground hl),ae_restrict_mem (μ:=volume) (measurableSet_Ioi (a:=(0:ℝ)))] with r h hr
  have eq : (fun x => (bubbleMassField l x:ℂ)) =ᶠ[𝓝 r] energyPrimitive (ground hl) := by
    filter_upwards [Ioi_mem_nhds (show 0<r from hr)] with x hx using (ground_primitive hl hx).symm
  exact h.unique (((bubble_jet l r).ofReal_comp).congr_of_eventuallyEq eq.symm)

private theorem profile_eventually (l : ℝ) {r : ℝ} (hr : 0<r) :
    ∀ᶠ n : ℕ in atTop, profile l n =ᶠ[𝓝 r] bubbleMassField l := by
  have ht : Tendsto k atTop atTop := tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  filter_upwards [ht.eventually_gt_atTop (2/r),ht.eventually_gt_atTop r] with n hn hlarge
  have hl : 2<k n*r := (div_lt_iff₀ hr).1 hn
  have hu : (k n)⁻¹*r<1 := by rw [←div_eq_inv_mul,div_lt_one (kp n)]; exact hlarge
  filter_upwards [(continuous_const.mul continuous_id).continuousAt.eventually_const_lt hl,
    (continuous_const.mul continuous_id).continuousAt.eventually_lt_const hu] with x hx hy
  change 2<k n*x at hx
  change (k n)⁻¹*x<1 at hy
  simp [profile,flat hx.le,tiny hy.le]

private theorem bubble_size (r : ℝ) : 0≤bubble r ∧ bubble r≤1 := by
  unfold bubble
  refine ⟨by positivity,inv_le_one_of_one_le₀ ?_⟩
  rw [Real.le_sqrt (by norm_num) (by positivity)]
  nlinarith [sq_nonneg r]

private theorem profile_bound {C l : ℝ} (hc : 0≤C) (bound : ∀ x≥0, |x*deriv step x|≤C)
    (n : ℕ) (r : ℝ) : |deriv (profile l n) r| ≤ (2*C+1)*Real.sqrt l*bubble (l*r) := by
  have hp := kp n
  have hb := bubble_size (l*r)
  by_cases hr : 0<r
  · let a := k n
    let b := (k n)⁻¹
    let s := step (a*r)
    let t := 1-step (b*r)
    have dx (c : ℝ) : HasDerivAt (fun y => step (c*y)) (deriv step (c*r)*c) r := by
      apply (sm.differentiable (by simp) _).hasDerivAt.comp
      simpa using (hasDerivAt_id r).const_mul c
    have jd := (((dx a).mul ((dx b).const_sub 1)).mul (bubble_jet l r)).deriv
    change deriv (profile l n) r = _ at jd
    rw [jd]
    change |(deriv step (a*r)*a*t+s*(-(deriv step (b*r)*b)))*(r*Real.sqrt l*bubble (l*r))+
      s*t*(Real.sqrt l*bubble (l*r)^3)|≤_
    have hs : |s|≤1 := by rw [abs_of_nonneg (size _).1]; exact (size _).2
    have ht : |t|≤1 := by dsimp [t]; rw [abs_of_nonneg (sub_nonneg.mpr (size _).2)]; linarith [(size (b*r)).1]
    have ha := bound (a*r) (mul_nonneg hp.le hr.le)
    have hb' := bound (b*r) (mul_nonneg (inv_pos.mpr hp).le hr.le)
    have hcube : (bubble (l*r))^3 ≤ bubble (l*r) := by
      simpa using pow_le_pow_of_le_one hb.1 hb.2 (show 1≤3 by decide)
    let W := bubble (l*r)
    let S := Real.sqrt l
    have p₁ : |((a*r)*deriv step (a*r))*t|≤C := (abs_mul _ _).le.trans
      ((mul_le_mul ha ht (abs_nonneg _) hc).trans_eq (mul_one _))
    have p₂ : |s*((b*r)*deriv step (b*r))|≤C := (abs_mul _ _).le.trans
      ((mul_le_mul hs hb' (abs_nonneg _) zero_le_one).trans_eq (one_mul _))
    have p₃ : |s*t|≤1 := (abs_mul _ _).le.trans ((mul_le_mul hs ht (abs_nonneg _) zero_le_one).trans_eq (one_mul _))
    have he : |((a*r)*deriv step (a*r))*t - s*((b*r)*deriv step (b*r))| ≤ 2*C :=
      (abs_sub _ _).trans (by linarith)
    have bs : 0≤S := Real.sqrt_nonneg _
    have bw : 0≤W := hb.1
    have first : |(((a*r)*deriv step (a*r))*t - s*((b*r)*deriv step (b*r)))*(S*W)| ≤
        2*C*(S*W) := by rw [abs_mul,abs_of_nonneg (mul_nonneg bs bw)]; gcongr
    have last : |(s*t)*(S*W^3)| ≤ S*W := by
      rw [abs_mul,abs_of_nonneg (mul_nonneg bs (pow_nonneg bw _))]
      exact (mul_le_mul p₃ (mul_le_mul_of_nonneg_left hcube bs) (mul_nonneg bs (pow_nonneg bw _)) zero_le_one).trans_eq (one_mul _)
    calc
      _ = |(((a*r)*deriv step (a*r))*t - s*((b*r)*deriv step (b*r)))*(S*W)+(s*t)*(S*W^3)| := by dsimp [S,W]; congr 1; ring
      _ ≤ _ := (abs_add_le _ _).trans (add_le_add first last)
      _ = _ := by dsimp [S,W]; ring
  · have eq : profile l n =ᶠ[𝓝 r] fun _ => 0 := by
      have h : k n*r<1 := lt_of_le_of_lt (mul_nonpos_of_nonneg_of_nonpos hp.le (le_of_not_gt hr)) zero_lt_one
      filter_upwards [(continuous_const.mul continuous_id).continuousAt.eventually_lt_const h] with x hx
      change k n*x<1 at hx
      simp [profile,tiny hx.le]
    rw [eq.deriv_eq]
    simp only [deriv_const',abs_zero]
    positivity [hb.1]

theorem cutoff_converges {l : ℝ} (hl : 0<l) : Tendsto
    (fun n => ‖smoothRay (profile l n) (profile_test l n)-ground hl‖) atTop (𝓝 0) := by
  let g := ground hl
  let F := fun (n : ℕ) (r : ℝ) => ‖((deriv (profile l n) r:ℝ):ℂ)-g r‖^2
  obtain ⟨C,hC,cb⟩ := step_bound
  let A := (2*C+2)*Real.sqrt l
  have hA : 0≤A := by dsimp [A]; positivity
  have pos := ground_jet hl
  have neg := ground_positive hl
  have gb : ∀ᵐ r : ℝ, ‖g r‖≤Real.sqrt l*bubble (l*r) := by
    filter_upwards [pos,neg] with r h₁ h₂
    have w := bubble_size (l*r)
    by_cases h : 0<r
    · change ‖ground hl r‖≤_
      rw [h₁ h,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (pow_nonneg w.1 _))]
      apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
      simpa using pow_le_pow_of_le_one w.1 w.2 (show 1≤3 by decide)
    · change ‖ground hl r‖≤_
      rw [h₂ (le_of_not_gt h),norm_zero]
      exact mul_nonneg (Real.sqrt_nonneg _) w.1
  have dct : Tendsto (fun n => ∫ r : ℝ, F n r) atTop (𝓝 (∫ _ : ℝ, (0:ℝ))) := by
    apply tendsto_integral_of_dominated_convergence (fun r : ℝ => A^2*(1+(l*r)^2)⁻¹)
    · intro n
      exact ((Complex.continuous_ofReal.comp ((profile_test l n).1.continuous_deriv (by simp))).aestronglyMeasurable.sub
        (Lp.aestronglyMeasurable g)).norm.pow 2
    · exact ((integrable_comp_mul_left_iff (fun x : ℝ => (1+x^2)⁻¹) hl.ne').2 integrable_inv_one_add_sq).const_mul _
    · intro n
      filter_upwards [gb] with r hr
      have b := (norm_sub_le ((deriv (profile l n) r:ℝ):ℂ) (g r)).trans
        (add_le_add (by simpa only [Complex.norm_real,Real.norm_eq_abs] using profile_bound hC cb n r) hr)
      have h : ‖((deriv (profile l n) r:ℝ):ℂ)-g r‖ ≤ A*bubble (l*r) := by
        apply b.trans_eq
        dsimp [A]; ring
      have bw : bubble (l*r)^2=(1+(l*r)^2)⁻¹ := by
        unfold bubble; rw [inv_pow,Real.sq_sqrt (by positivity)]
      change ‖‖((deriv (profile l n) r:ℝ):ℂ)-g r‖^2‖≤_
      rw [Real.norm_of_nonneg (sq_nonneg _),←bw,←mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) h 2
    · filter_upwards [pos,neg] with r hp hn
      apply tendsto_const_nhds.congr' 
      by_cases pr : 0<r
      · filter_upwards [profile_eventually l pr] with n he
        simp [F,g,he.deriv_eq,(bubble_jet l r).deriv,hp pr]
      · apply Eventually.of_forall
        intro n
        have out : r∉tsupport (profile l n) := fun h => pr ((profile_test l n).2.2 h)
        simp [F,g,deriv_of_notMem_tsupport out,hn (le_of_not_gt pr)]
  have nsq (n : ℕ) : ‖smoothRay (profile l n) (profile_test l n)-g‖^2 = ∫ r, F n r := by
    rw [← real_inner_self_eq_norm_sq,L2.inner_def]
    simp only [real_inner_self_eq_norm_sq]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub (smoothRay (profile l n) (profile_test l n)) g,
      smoothRay_ae (profile l n) (profile_test l n)] with r hd ha
    simp only [hd,Pi.sub_apply,ha,F]
  simpa only [← nsq,integral_zero,Real.sqrt_zero,Real.sqrt_sq (norm_nonneg _),g] using dct.sqrt

/-- Every sufficiently deep space in the one fixed Galerkin hierarchy
approximates the arbitrary scaled ground state in the full energy norm. -/
theorem eventually_approximate_ground_real {l ε : ℝ} (hl : 0<l) (hε : 0<ε) :
    ∀ᶠ n in atTop, ∃ z : Fin (count n) → ℝ, ‖model (frame n) (fun i => (z i:ℂ))-ground hl‖<ε := by
  have e := (cutoff_converges hl).eventually_lt_const (show (0:ℝ)<ε/2 by linarith)
  obtain ⟨j,hj⟩ := e.exists
  filter_upwards [eventually_approximate_test_real (profile_test l j) (show 0<ε/2 by linarith)] with n hn
  obtain ⟨z,hz⟩ := hn
  refine ⟨z,?_⟩
  exact (norm_sub_le_norm_sub_add_norm_sub _ (smoothRay (profile l j) (profile_test l j)) _).trans_lt (by linarith)

/-- Every sufficiently deep space in the one fixed Galerkin hierarchy
approximates the arbitrary scaled ground state in the full energy norm. -/
theorem eventually_approximate_ground {l ε : ℝ} (hl : 0<l) (hε : 0<ε) :
    ∀ᶠ n in atTop, ∃ z : Fin (count n) → ℂ, ‖model (frame n) z-ground hl‖<ε := by
  filter_upwards [eventually_approximate_ground_real hl hε] with n hn
  obtain ⟨z,hz⟩ := hn
  exact ⟨fun i => (z i:ℂ),hz⟩

#print axioms eventually_approximate_ground_real
#print axioms cutoff_converges
#print axioms eventually_approximate_ground
end HBL.TypeIIDynamicSelection.QuadraticGalerkinGroundCutoff
