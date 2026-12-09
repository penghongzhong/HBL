import HBL.TypeIIDynamicSelection.QuadraticGalerkinJointDensity
import HBL.TypeIIDynamicSelection.QuadraticRadiationCoordinate
import HBL.TypeIIDynamicSelection.QuadraticSourcePrimitive
import HBL.TypeIIDynamicSelection.QuadraticOriginCutoff

/-! Joint approximation of the matched physical radiation. On the positive
ray its primitive is exactly r h(r). A smooth extension and a shrinking
origin cutoff give compact tests in the fixed Galerkin hierarchy. -/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff BigOperators
namespace HBL.TypeIIDynamicSelection.QuadraticGalerkinMatchedDensity
open TerminalMassRigidity QuadraticGalerkinJointDensity QuadraticRadiationCoordinate
open QuadraticTerminalRadiation QuadraticGalerkinTests QuadraticGalerkinHierarchy
open QuadraticGalerkinEnergyDensity QuadraticGalerkinFlow QuadraticOriginCutoff

private def B (δ d r : ℝ) := (1-Real.smoothTransition (r/δ-1))*Real.smoothTransition (r/δ+1)*(r/2+d*r^2)
private def F (δ d r : ℝ) := r*B δ d r
private theorem b_smooth (δ d : ℝ) : ContDiff ℝ ∞ (B δ d) := by unfold B; fun_prop
private theorem f_smooth (δ d : ℝ) : ContDiff ℝ ∞ (F δ d) := contDiff_id.mul (b_smooth δ d)
private theorem f_compact {δ : ℝ} (hd : 0<δ) (d : ℝ) : HasCompactSupport (F δ d) := by
  apply HasCompactSupport.of_support_subset_isCompact (K:=Icc (-δ) (2*δ)) isCompact_Icc
  intro r hr
  by_contra! hn
  by_cases h : r < -δ
  · have j : r/δ ≤ -1 := (div_le_iff₀ hd).2 (by linarith)
    exact hr (by simp [F,B,Real.smoothTransition.zero_of_nonpos (show r/δ+1≤0 by linarith)])
  · have j : 2≤r/δ := (le_div_iff₀ hd).2 (le_of_not_ge (fun v => hn ⟨le_of_not_gt h,v⟩))
    exact hr (by simp [F,B,Real.smoothTransition.one_of_one_le (show 1≤r/δ-1 by linarith)])
private theorem f_eq {δ r : ℝ} (hd : 0<δ) (d : ℝ) (hr : 0<r) :
    F δ d r=r*radiation δ d r := by
  simp [F,B,radiation,cutoff,abs_of_pos hr,Real.smoothTransition.one_of_one_le
    (show 1≤r/δ+1 by linarith [div_nonneg hr.le hd.le])]

private def raw (δ d : ℝ) := (Ioi (0:ℝ)).indicator (fun r => (F δ d r:ℂ))
private theorem mem {δ : ℝ} (hd : 0<δ) (d : ℝ) : MemLp (raw δ d) 2 volume := by
  apply MemLp.indicator measurableSet_Ioi.nullMeasurableSet
  exact (Complex.continuous_ofReal.comp (f_smooth δ d).continuous).memLp_of_hasCompactSupport
    ((f_compact hd d).comp_left (g:=Complex.ofReal) rfl)
def matchedPrimitive {δ : ℝ} (hd : 0<δ) (d : ℝ) : RayL2 := (mem hd d).toLp _
theorem matchedPrimitive_ae {δ : ℝ} (hd : 0<δ) (d : ℝ) : (matchedPrimitive hd d : ℝ → ℂ) =ᵐ[volume]
    (Ioi (0:ℝ)).indicator (fun r => ((r*radiation δ d r:ℝ):ℂ)) := by
  filter_upwards [(mem hd d).coeFn_toLp] with r h
  change matchedPrimitive hd d r=raw δ d r at h
  rw [h,raw]
  by_cases hr : 0<r <;> simp [hr,f_eq hd d,Set.mem_Ioi]

private theorem target_jet {δ : ℝ} (hd : 0<δ) (d : ℝ) : ∀ᵐ r : ℝ, 0<r →
    radiationCoordinate hd d r = ((deriv (F δ d) r:ℝ):ℂ) := by
  apply (ae_restrict_iff' measurableSet_Ioi).1
  filter_upwards [QuadraticSourcePrimitive.primitive_jet (radiationCoordinate hd d),
    ae_restrict_mem (μ:=volume) (measurableSet_Ioi (a:=(0:ℝ)))] with r h hr
  have eq : (fun x => (F δ d x:ℂ)) =ᶠ[𝓝 r] energyPrimitive (radiationCoordinate hd d) := by
    filter_upwards [Ioi_mem_nhds (show 0<r from hr)] with x hx
    rw [f_eq hd d hx,radiation_primitive hd d hx]
  exact h.unique ((((f_smooth δ d).differentiable (by simp) r).hasDerivAt.ofReal_comp).congr_of_eventuallyEq eq.symm)

private theorem profile_test {δ : ℝ} (hd : 0<δ) (d : ℝ) (n : ℕ) :
    Test (truncated n (F δ d)) := admissible n (f_smooth δ d) (f_compact hd d)

private def box (R : ℝ) : RayL2 := indicatorConstLp 2 (s:=Ioc (0:ℝ) R) measurableSet_Ioc
  (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top) (1:ℂ)
private theorem norm_local {u v : RayL2} {K R : ℝ} (hr : 0≤R)
    (h : ∀ᵐ x : ℝ, (x∈Ioc (0:ℝ) R → ‖u x-v x‖≤K) ∧ (x∉Ioc (0:ℝ) R → u x=v x)) :
    ‖u-v‖≤K*Real.sqrt R := by
  have sz : ‖box R‖=Real.sqrt R := by
    unfold box
    rw [norm_indicatorConstLp (by norm_num) (by norm_num),measureReal_def,Real.volume_Ioc]
    simp [Real.sqrt_eq_rpow,ENNReal.toReal_ofReal hr]
  rw [←sz]
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  have aeBox : (box R : ℝ → ℂ)=ᵐ[volume] (Ioc (0:ℝ) R).indicator (fun _ => (1:ℂ)) := indicatorConstLp_coeFn
  filter_upwards [Lp.coeFn_sub u v,aeBox,h] with r he hb hh
  rw [he,Pi.sub_apply,hb]
  by_cases h' : r∈Ioc (0:ℝ) R
  · simpa only [indicator_of_mem h',norm_one,mul_one] using hh.1 h'
  · simp [h',hh.2 h']

private def k (n : ℕ) := (n:ℝ)+1
private theorem kp (n : ℕ) : 0<k n := by unfold k; positivity

private theorem outer_eq (n : ℕ) {φ : ℝ → ℝ} {r : ℝ} (hr : 2/k n<r) :
    truncated n φ =ᶠ[𝓝 r] φ := by
  have j : 2<k n*r := by rw [mul_comm]; exact (div_lt_iff₀ (kp n)).1 hr
  filter_upwards [(continuous_const.mul continuous_id).continuousAt.eventually_const_lt j] with x hx
  change 2<k n*x at hx
  change Real.smoothTransition (k n*x-1)*φ x=φ x
  rw [Real.smoothTransition.one_of_one_le (by linarith),one_mul]

private theorem layer_bound (δ d : ℝ) : ∃ K : ℝ, 0≤K ∧ ∀ (n : ℕ) (r : ℝ), r∈Ioc (0:ℝ) (2/k n) →
    |truncated n (F δ d) r-F δ d r|≤K ∧ |deriv (truncated n (F δ d)) r-deriv (F δ d) r|≤K := by
  have sm : ContDiff ℝ ∞ step := Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const)
  obtain ⟨C,c⟩ := (isCompact_Icc (a:=(0:ℝ)) (b:=2)).exists_bound_of_continuousOn
    (continuous_id.mul (sm.continuous_deriv (by simp))).continuousOn
  obtain ⟨A,a⟩ := (isCompact_Icc (a:=(0:ℝ)) (b:=2)).exists_bound_of_continuousOn (b_smooth δ d).continuous.continuousOn
  obtain ⟨P,p⟩ := (isCompact_Icc (a:=(0:ℝ)) (b:=2)).exists_bound_of_continuousOn (f_smooth δ d).continuous.continuousOn
  obtain ⟨D,db⟩ := (isCompact_Icc (a:=(0:ℝ)) (b:=2)).exists_bound_of_continuousOn
    ((f_smooth δ d).continuous_deriv (by simp)).continuousOn
  refine ⟨|C| *|A| +2*|D| +2*|P|,by positivity,?_⟩
  intro n r hr
  have h1 : 1≤k n := le_add_of_nonneg_left (Nat.cast_nonneg n)
  have hr2 : r≤2 := by
    have u := (le_div_iff₀ (kp n)).1 hr.2
    nlinarith [mul_nonneg hr.1.le (sub_nonneg.mpr h1)]
  have hkr : k n*r∈Icc (0:ℝ) 2 :=
    ⟨mul_nonneg (kp n).le hr.1.le,by rw [mul_comm]; exact (le_div_iff₀ (kp n)).1 hr.2⟩
  have x : r∈Icc (0:ℝ) 2 := ⟨hr.1.le,hr2⟩
  have A' : |B δ d r|≤|A| := (a r x).trans (le_abs_self _)
  have P' : |F δ d r|≤|P| := (p r x).trans (le_abs_self _)
  have D' : |deriv (F δ d) r|≤|D| := (db r x).trans (le_abs_self _)
  have C' : |k n*r*deriv step (k n*r)|≤|C| := (c _ hkr).trans (le_abs_self _)
  have sc : |step (k n*r)|≤1 := by
    change |Real.smoothTransition _|≤1
    rw [abs_of_nonneg (Real.smoothTransition.nonneg _)]
    exact Real.smoothTransition.le_one _
  have sd : HasDerivAt (fun y => step (k n*y)) (deriv step (k n*r)*k n) r :=
    (sm.differentiable (by simp) _).hasDerivAt.comp r (by simpa using (hasDerivAt_id r).const_mul (k n))
  have der := (sd.mul (((f_smooth δ d).differentiable (by simp) r).hasDerivAt)).deriv
  change deriv (truncated n (F δ d)) r=_ at der
  have sF : |step (k n*r)*F δ d r|≤|P| := (abs_mul ..).le.trans
    ((mul_le_mul sc P' (abs_nonneg _) zero_le_one).trans_eq (one_mul _))
  have sD : |step (k n*r)*deriv (F δ d) r|≤|D| := (abs_mul ..).le.trans
    ((mul_le_mul sc D' (abs_nonneg _) zero_le_one).trans_eq (one_mul _))
  have cross : |deriv step (k n*r)*k n*F δ d r|≤|C| *|A| := by
    rw [show deriv step (k n*r)*k n*F δ d r=(k n*r*deriv step (k n*r))*B δ d r by unfold F; ring,abs_mul]
    exact mul_le_mul C' A' (abs_nonneg _) (abs_nonneg _)
  constructor
  · exact (abs_sub ..).trans (by change |step (k n*r)*F δ d r| +|F δ d r|≤_; linarith [mul_nonneg (abs_nonneg C) (abs_nonneg A),abs_nonneg D])
  · rw [der]
    apply (abs_sub ..).trans
    apply (add_le_add (abs_add_le ..) (le_refl _)).trans
    linarith [abs_nonneg P]

private theorem cutoff_errors {δ : ℝ} (hd : 0<δ) (d : ℝ) : ∃ K : ℝ, 0≤K ∧ ∀ n : ℕ,
    ‖smoothRay (truncated n (F δ d)) (profile_test hd d n)-radiationCoordinate hd d‖≤K*Real.sqrt (2/k n) ∧
    ‖testMass (truncated n (F δ d)) (profile_test hd d n)-matchedPrimitive hd d‖≤K*Real.sqrt (2/k n) := by
  obtain ⟨K,hK,b⟩ := layer_bound δ d
  refine ⟨K,hK,?_⟩
  intro n
  let φ := truncated n (F δ d)
  have hφ : Test φ := profile_test hd d n
  have ne (r : ℝ) (hr : r≤0) : r∉tsupport φ := fun h => hr.not_gt (hφ.2.2 h)
  have toC (x y : ℝ) : ‖(x:ℂ)-(y:ℂ)‖=|x-y| := by rw [←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
  have nn : 0≤2/k n := div_nonneg zero_le_two (kp n).le
  constructor
  · apply norm_local nn
    filter_upwards [smoothRay_ae φ hφ,target_jet hd d,radiation_positive hd d] with r hg hj hneg
    constructor
    · intro hr
      rw [hg,hj hr.1,toC]
      exact (b n r hr).2
    · intro hr
      rw [hg]
      by_cases hp : 0<r
      · rw [hj hp,(outer_eq n (φ:=F δ d) (lt_of_not_ge (fun v => hr ⟨hp,v⟩))).deriv_eq]
      · rw [hneg (le_of_not_gt hp),deriv_of_notMem_tsupport (ne r (le_of_not_gt hp)),Complex.ofReal_zero]
  · apply norm_local nn
    filter_upwards [testMass_ae φ hφ,matchedPrimitive_ae hd d] with r hg hj
    constructor
    · intro hr
      rw [hg,hj,indicator_of_mem (s:=Ioi (0:ℝ)) hr.1,←f_eq hd d hr.1,toC]
      exact (b n r hr).1
    · intro hr
      rw [hg,hj]
      by_cases hp : 0<r
      · rw [indicator_of_mem (s:=Ioi (0:ℝ)) hp,←f_eq hd d hp]
        exact congrArg Complex.ofReal ((outer_eq n (φ:=F δ d) (lt_of_not_ge (fun v => hr ⟨hp,v⟩))).self_of_nhds)
      · simp only [indicator_of_notMem (s:=Ioi (0:ℝ)) hp,
          image_eq_zero_of_notMem_tsupport (ne r (le_of_not_gt hp)),Complex.ofReal_zero]

theorem smooth_matched_limit {δ : ℝ} (hd : 0<δ) (d : ℝ) :
    ∃ (v : ℕ→ℝ→ℝ) (hv : ∀ n, Test (v n)),
      Tendsto (fun n => smoothRay (v n) (hv n)) atTop (𝓝 (radiationCoordinate hd d)) := by
  obtain ⟨K,_,hK⟩ := cutoff_errors hd d
  have ht : Tendsto k atTop atTop := tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  have small : Tendsto (fun n => K*Real.sqrt (2/k n)) atTop (𝓝 0) := by
    simpa using ((ht.const_div_atTop 2).sqrt.const_mul K)
  refine ⟨fun n => truncated n (F δ d),profile_test hd d,?_⟩
  exact tendsto_iff_norm_sub_tendsto_zero.mpr
    (squeeze_zero (fun _ => norm_nonneg _) (fun n => (hK n).1) small)

theorem eventually_approximate_matched {δ : ℝ} (hd : 0<δ) (d : ℝ) {ε : ℝ} (he : 0<ε) :
    ∀ᶠ n in atTop, ∃ y : Fin (count n) → ℝ,
      ‖model (frame n) (fun i => (y i:ℂ))-radiationCoordinate hd d‖<ε ∧
      ‖primitiveModel (frame n) (fun i => (y i:ℂ))-matchedPrimitive hd d‖<ε := by
  obtain ⟨K,_,hK⟩ := cutoff_errors hd d
  have ht : Tendsto k atTop atTop := tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  have small : Tendsto (fun n => K*Real.sqrt (2/k n)) atTop (𝓝 0) := by
    simpa using ((ht.const_div_atTop 2).sqrt.const_mul K)
  have he' : 0<ε/2 := half_pos he
  obtain ⟨m,hm⟩ := (small.eventually_lt_const he').exists
  filter_upwards [eventually_approximate_test_H1 (profile_test hd d m) he'] with n hn
  obtain ⟨y,e,p⟩ := hn
  refine ⟨y,(norm_sub_le_norm_sub_add_norm_sub _ (smoothRay _ (profile_test hd d m)) _).trans_lt ?_,
    (norm_sub_le_norm_sub_add_norm_sub _ (testMass _ (profile_test hd d m)) _).trans_lt ?_⟩
  · linarith [(hK m).1]
  · linarith [(hK m).2]

#print axioms smooth_matched_limit
#print axioms matchedPrimitive_ae
#print axioms eventually_approximate_matched
end HBL.TypeIIDynamicSelection.QuadraticGalerkinMatchedDensity
