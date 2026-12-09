import HBL.TypeIIDynamicSelection.RadiativeMassCalibration
import HBL.TypeIIDynamicSelection.QuadraticGalerkinEnergyDensity
import HBL.TypeIIDynamicSelection.QuadraticGalerkinSequence
import HBL.TypeIIDynamicSelection.QuadraticOriginCutoff

/-! Prescribed terminal mass, transverse slope and physical current are
jointly approximated in the same canonical Galerkin space. The pointwise
current uses convergence of the derivative on the fixed positive radius. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology BigOperators
namespace HBL.TypeIIDynamicSelection.DynamicMassRadius
open TerminalMassRigidity QuadraticGalerkinHierarchy QuadraticGalerkinTests
open QuadraticGalerkinFlow QuadraticGalerkinHartree QuadraticGalerkinSequence QuadraticOriginCutoff

private theorem family_approx {g : ℝ → ℝ} (hg : Test g) {ε : ℝ} (he : 0<ε) (l : ℝ) :
    ∃ j, (∀ r, |family j r-g r| ≤ ε) ∧ |deriv (family j) l-deriv g l| ≤ ε := by
  obtain ⟨k,sg,ha⟩ := dense_tests hg
  have u : 0<upper k := by unfold upper; positivity
  let δ := ε/(upper k+1)
  have dp : 0<δ := div_pos he (by linarith)
  have d1 : δ*(upper k+1)=ε := div_mul_cancel₀ _ (by linarith)
  have d0 : δ ≤ ε := by nlinarith only [d1,mul_nonneg dp.le u.le]
  obtain ⟨j,sj,jet⟩ := ha δ dp
  refine ⟨j,?_,?_⟩
  · intro r
    rw [abs_sub_comm]
    by_cases h : r∈QuadraticGalerkinTests.window k
    · exact ((jet r h).1).trans d0
    · have z1 : g r=0 := by by_contra hn; exact h (sg (subset_tsupport g (Function.mem_support.mpr hn)))
      have z2 : family j r=0 := by by_contra hn; exact h (sj (subset_tsupport _ (Function.mem_support.mpr hn)))
      simpa only [z1,z2,sub_self,abs_zero] using he.le
  · rw [abs_sub_comm]
    by_cases h : l∈QuadraticGalerkinTests.window k
    · exact (QuadraticGalerkinEnergyDensity.derivative_bound hg (family_test j) sg sj dp.le
        (fun r hr => (jet r hr).2) l h).trans (by linarith)
    · have e1 : l∉tsupport g := fun hl => h (sg hl)
      have e2 : l∉tsupport (family j) := fun hl => h (sj hl)
      have d1 : deriv g l=0 := by by_contra h; exact e1 (support_deriv_subset h)
      have d2 : deriv (family j) l=0 := by by_contra h; exact e2 (support_deriv_subset h)
      simpa only [d1,d2,sub_self,abs_zero] using he.le

private def modelPair (a b : ℝ → ℝ) (r : ℝ) : ℂ := (a r:ℂ)+(b r:ℂ)*Complex.I

private theorem pair_deriv {a b : ℝ → ℝ} {r : ℝ} (ha : DifferentiableAt ℝ a r) (hb : DifferentiableAt ℝ b r) :
    deriv (modelPair a b) r = ((deriv a r : ℝ):ℂ)+((deriv b r : ℝ):ℂ)*Complex.I :=
  (ha.hasDerivAt.ofReal_comp.add (hb.hasDerivAt.ofReal_comp.mul_const Complex.I)).deriv

private theorem represent_pair (i j n : ℕ) (hi : i<n) (hj : j<n) :
    ∃ z : Fin (count n) → ℂ, massField (frame n) z = modelPair (family i) (family j) := by
  obtain ⟨a,ea⟩ := represented n ⟨i,hi⟩
  obtain ⟨b,eb⟩ := represented n ⟨j,hj⟩
  refine ⟨fun k => (a k : ℂ)+(b k:ℂ)*Complex.I,?_⟩
  funext r
  dsimp [massField,modelPair]
  rw [ea r,eb r]
  push_cast
  rw [Finset.sum_mul]
  simp only [add_mul,Finset.sum_add_distrib]
  congr 1
  exact Finset.sum_congr rfl (fun k _ => by ring)

private theorem component_sequence {g : ℝ → ℝ} (hg : ContDiff ℝ (⊤ : ℕ∞) g)
    (hc : HasCompactSupport g) {l : ℝ} (hl : 0<l) :
    ∃ j : ℕ → ℕ, (∀ r>0, Tendsto (fun n => family (j n) r) atTop (𝓝 (g r))) ∧
      Tendsto (fun n => deriv (family (j n)) l) atTop (𝓝 (deriv g l)) ∧
      ∀ n r, |family (j n) r| ≤ 1+|g r| := by
  let ε (n : ℕ) : ℝ := 1/((n:ℝ)+1)
  have pos (n : ℕ) : 0<ε n := by dsimp [ε];positivity
  have small : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose j val slope using (fun n => family_approx (admissible n hg hc) (pos n) l)
  have bydist {a : ℕ → ℝ} {z : ℝ} (b : ∀ᶠ n in atTop, |a n-z|≤ε n) :
      Tendsto a atTop (𝓝 z) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) _ small
    simpa only [Real.norm_eq_abs] using b
  refine ⟨j,?_,?_,?_⟩
  · intro r hr
    apply bydist
    filter_upwards [eventually_agrees hr g] with n he
    simpa only [←he.eq_of_nhds] using val n r
  · apply bydist
    filter_upwards [eventually_agrees hl g] with n he
    simpa only [←he.deriv_eq] using slope n
  · intro n r
    have e : ε n ≤ 1 := by unfold ε; rw [div_le_one (by positivity)]; linarith only [Nat.cast_nonneg (α:=ℝ) n]
    have b : |truncated n g r| ≤ |g r| := by
      unfold truncated step
      rw [abs_mul,abs_of_nonneg (Real.smoothTransition.nonneg _)]
      exact mul_le_of_le_one_left (abs_nonneg _) (Real.smoothTransition.le_one _)
    have v := abs_add_le (family (j n) r-truncated n g r) (truncated n g r)
    simp only [sub_add_cancel] at v
    linarith [val n r]

private theorem observations {F : ℝ → ℂ} (smooth : ContDiff ℝ (⊤ : ℕ∞) F)
    (comp : HasCompactSupport F) {l : ℝ} (hl : 0<l) :
    ∃ i j : ℕ → ℕ, let P := fun n => modelPair (family (i n)) (family (j n))
      Tendsto (fun n => massInside (fun _ => P n) 0 l) atTop (𝓝 (massInside (fun _ => F) 0 l)) ∧
      Tendsto (fun n => current (fun _ => P n) 0 l) atTop (𝓝 (current (fun _ => F) 0 l)) ∧
      Tendsto (fun n => transverse massFraction (fun _ => P n) 0 l) atTop (𝓝 (transverse massFraction (fun _ => F) 0 l)) ∧
      Tendsto (fun n => ∫r in (5:ℝ)..6, ‖P n r‖^2) atTop (𝓝 (∫r in (5:ℝ)..6, ‖F r‖^2)) := by
  let a := fun r => (F r).re
  let b := fun r => (F r).im
  have ca : ContDiff ℝ (⊤ : ℕ∞) a := Complex.reCLM.contDiff.comp smooth
  have cb : ContDiff ℝ (⊤ : ℕ∞) b := Complex.imCLM.contDiff.comp smooth
  obtain ⟨i,vi,di,bi⟩ := component_sequence ca (comp.comp_left (g:=Complex.re) rfl) hl
  obtain ⟨j,vj,dj,bj⟩ := component_sequence cb (comp.comp_left (g:=Complex.im) rfl) hl
  let P := fun n => modelPair (family (i n)) (family (j n))
  have ab : modelPair a b = F := funext (fun r => Complex.re_add_im (F r))
  have val {r : ℝ} (hr : 0<r) : Tendsto (fun n => P n r) atTop (𝓝 (F r)) := by
    rw [←ab]
    exact ((Complex.continuous_ofReal.tendsto _).comp (vi r hr)).add (((Complex.continuous_ofReal.tendsto _).comp (vj r hr)).mul_const _)
  have jet : Tendsto (fun n => deriv (P n) l) atTop (𝓝 (deriv F l)) := by
    rw [←ab,pair_deriv (ca.differentiable (by simp) l) (cb.differentiable (by simp) l)]
    have e (n : ℕ) : deriv (P n) l=_ := pair_deriv ((family_test (i n)).1.differentiable (by simp) l)
      ((family_test (j n)).1.differentiable (by simp) l)
    simp_rw [e]
    exact ((Complex.continuous_ofReal.tendsto _).comp di).add (((Complex.continuous_ofReal.tendsto _).comp dj).mul_const _)
  have cp (n : ℕ) : Continuous (P n) :=
    (Complex.continuous_ofReal.comp (family_test (i n)).1.continuous).add
      ((Complex.continuous_ofReal.comp (family_test (j n)).1.continuous).mul continuous_const)
  have localMass (a₀ b₀ : ℝ) (ha₀ : 0≤a₀) (hab : a₀≤b₀) :
      Tendsto (fun n => ∫r in a₀..b₀, ‖P n r‖^2) atTop (𝓝 (∫r in a₀..b₀, ‖F r‖^2)) := by
    simp only [intervalIntegral.integral_of_le hab]
    let D := fun r => (2+|a r|+|b r|)^2
    have cd : Continuous D := ((continuous_const.add ca.continuous.abs).add cb.continuous.abs).pow 2
    apply tendsto_integral_of_dominated_convergence D (fun n => ((cp n).norm.pow 2).aestronglyMeasurable)
      (cd.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
    · intro n
      filter_upwards with r
      change ‖‖P n r‖^2‖ ≤ D r
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      apply pow_le_pow_left₀ (norm_nonneg _)
      have h := norm_add_le ((family (i n) r:ℝ):ℂ) (((family (j n) r:ℝ):ℂ)*Complex.I)
      rw [norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs] at h
      exact h.trans (by linarith [bi n r,bj n r])
    · filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioc (a:=a₀) (b:=b₀))] with r hr
      exact (val (ha₀.trans_lt hr.1)).norm.pow 2
  refine ⟨i,j,localMass 0 l le_rfl hl.le,?_,?_,localMass 5 6 (by norm_num) (by norm_num)⟩
  · exact Complex.continuous_im.continuousAt.tendsto.comp ((val hl).star.mul jet)
  · exact tendsto_const_nhds.sub ((val hl).norm.pow 2)

private theorem joint_terminal {l ε : ℝ} (hl : 0<l) (he : 0<ε) (τ : ℝ)
    (q : RayL2) (F : ℝ → ℂ) (sm : ContDiff ℝ (⊤ : ℕ∞) F) (hc : HasCompactSupport F)
    (repr : ∀ r : ℝ, 0≤r → energyPrimitive q r=F r)
    (mass : massInside (fun _ => energyPrimitive q) 0 l=massFraction*l^2)
    (den : transverse massFraction (fun _ => energyPrimitive q) 0 l=(3-Real.pi)*l/2)
    (ratio : current (fun _ => energyPrimitive q) 0 l/transverse massFraction (fun _ => energyPrimitive q) 0 l=√l) :
    ∀ᶠ n : ℕ in atTop, ∃ z : Fin (count n) → ℂ,
      let V := fun t => energyPrimitive (orbit n τ z t)
      |massInside V τ l-massFraction*l^2|<ε ∧
      |transverse massFraction V τ l-(3-Real.pi)*l/2|<ε ∧
      |current V τ l/transverse massFraction V τ l-√l|<ε ∧
      |(∫r in (5:ℝ)..6, ‖V τ r‖^2)-(∫r in (5:ℝ)..6, ‖energyPrimitive q r‖^2)|<ε := by
  obtain ⟨i,j,M,J,D,S⟩ := observations sm hc hl
  let P := fun n => modelPair (family (i n)) (family (j n))
  have localEq : energyPrimitive q =ᶠ[𝓝 l] F := by
    filter_upwards [Ioi_mem_nhds hl] with r hr using repr r (le_of_lt hr)
  have mass_eq : massInside (fun _ => F) 0 l = massFraction*l^2 := by
    apply Eq.trans _ mass
    apply intervalIntegral.integral_congr
    intro r hr
    rw [uIcc_of_le hl.le] at hr
    change ‖F r‖^2=‖energyPrimitive q r‖^2
    rw [repr r hr.1]
  have den_eq : transverse massFraction (fun _ => F) 0 l = (3-Real.pi)*l/2 := by
    apply Eq.trans _ den
    change 2*massFraction*l-‖F l‖^2=2*massFraction*l-‖energyPrimitive q l‖^2
    rw [repr l hl.le]
  have current_eq : current (fun _ => F) 0 l = current (fun _ => energyPrimitive q) 0 l := by
    change (star (F l)*deriv F l).im=(star (energyPrimitive q l)*deriv (energyPrimitive q) l).im
    rw [localEq.deriv_eq,repr l hl.le]
  have hn : transverse massFraction (fun _ => F) 0 l ≠ 0 := by
    rw [den_eq]
    exact (div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (sub_neg.mpr Real.pi_gt_three) hl) (by norm_num)).ne
  have shell_eq : (∫r in (5:ℝ)..6, ‖F r‖^2) = ∫r in (5:ℝ)..6, ‖energyPrimitive q r‖^2 := by
    apply intervalIntegral.integral_congr
    intro r hr
    rw [uIcc_of_le (by norm_num : (5:ℝ)≤6)] at hr
    exact congrArg (fun v : ℂ => ‖v‖^2) (repr r (by linarith [hr.1])).symm
  rw [shell_eq] at S
  have R := J.div D hn
  rw [mass_eq] at M
  rw [current_eq,den_eq,←den,ratio] at R
  rw [den_eq] at D
  have small {v : ℕ → ℝ} {w : ℝ} (h : Tendsto v atTop (𝓝 w)) :
      ∀ᶠ n in atTop, |v n-w|<ε := by simpa only [Real.dist_eq] using (Metric.tendsto_nhds.mp h ε he)
  obtain ⟨m,hm,hd,hr,hs⟩ := ((small M).and ((small D).and ((small R).and (small S)))).exists
  filter_upwards [eventually_gt_atTop (i m),eventually_gt_atTop (j m)] with n hi hj
  obtain ⟨z,hz⟩ := represent_pair (i m) (j m) n hi hj
  have term : energyPrimitive (orbit n τ z τ) = P m := by
    funext r
    rw [orbit_start]
    exact (primitive_model (frame n) z r).trans (congrFun hz r)
  refine ⟨z,?_⟩
  change |(∫ r in (0:ℝ)..l, ‖energyPrimitive (orbit n τ z τ) r‖^2)-_|<ε ∧
    |2*massFraction*l-‖energyPrimitive (orbit n τ z τ) l‖^2-_|<ε ∧
    |(star (energyPrimitive (orbit n τ z τ) l)*deriv (energyPrimitive (orbit n τ z τ)) l).im /
      (2*massFraction*l-‖energyPrimitive (orbit n τ z τ) l‖^2)-_|<ε ∧
    |(∫r in (5:ℝ)..6, ‖energyPrimitive (orbit n τ z τ) r‖^2)-_|<ε
  rw [term]
  exact ⟨hm,hd,hr,hs⟩

/-- The physical mass and current at a prescribed positive radius are
simultaneously realized to any requested accuracy on true finite orbits. -/
theorem eventually_calibrated_orbits {l ε : ℝ} (hl : 0<l) (he : 0<ε) (τ : ℝ) :
    ∀ᶠ n : ℕ in atTop, ∃ z : Fin (count n) → ℂ,
      let F := fun t => energyPrimitive (orbit n τ z t)
      |massInside F τ l-massFraction*l^2|<ε ∧
      |transverse massFraction F τ l-(3-Real.pi)*l/2|<ε ∧
      |current F τ l/transverse massFraction F τ l-√l|<ε := by
  obtain ⟨q,F,sm,hc,repr,_,_,mass,den,ratio⟩ := exists_smooth_calibrated_snapshot hl
  filter_upwards [joint_terminal hl he τ q F sm hc repr mass den ratio] with n hn
  obtain ⟨z,h₁,h₂,h₃,_⟩ := hn
  exact ⟨z,h₁,h₂,h₃⟩

/-- On the same terminal Galerkin state, the exterior annulus carries
mass within ε of η² while the three core quantities are calibrated. -/
theorem eventually_radiative_calibrated_orbits {l ε η : ℝ} (hl : 0<l) (hl1 : l<1)
    (he : 0<ε) (hη : 0<η) (τ : ℝ) :
    ∀ᶠ n : ℕ in atTop, ∃ z : Fin (count n) → ℂ,
      let F := fun t => energyPrimitive (orbit n τ z t)
      |massInside F τ l-massFraction*l^2|<ε ∧
      |transverse massFraction F τ l-(3-Real.pi)*l/2|<ε ∧
      |current F τ l/transverse massFraction F τ l-√l|<ε ∧
      |(∫r in (5:ℝ)..6, ‖F τ r‖^2)-η^2|<ε := by
  obtain ⟨q,F,sm,hc,repr,_,_,mass,den,ratio,_,_,shell,_⟩ :=
    RadiativeMassCalibration.exists_radiative_calibration hl hl1 hη
  simpa only [shell] using joint_terminal hl he τ q F sm hc repr mass den ratio

#print axioms eventually_calibrated_orbits
#print axioms eventually_radiative_calibrated_orbits

end HBL.TypeIIDynamicSelection.DynamicMassRadius
