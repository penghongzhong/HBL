import HBL.TypeIIDynamicSelection.GalerkinMassBalance
import HBL.TypeIIDynamicSelection.QuadraticGalerkinJointDensity
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Calculus.Deriv.Support

/-! On a fixed compact positive test profile the projected dynamics' effective
flux converges to the physical current. The actual coefficient ODE gives the
orthogonal projection of the physical forcing. A smooth one-sided cutoff
approximates the truncated profile in the canonical Galerkin spaces. -/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology BigOperators InnerProductSpace Classical
namespace HBL.TypeIIDynamicSelection.GalerkinTerminalEffectiveFlux
open TerminalMassRigidity QuadraticGalerkinHartree QuadraticGalerkinFlow
open QuadraticGalerkinTests QuadraticGalerkinJointDensity QuadraticGalerkinHierarchy
open QuadraticGalerkinSequence GalerkinMassBalance DynamicMassRadius FiniteMassBalance
open HBL.Modulation.Monopole HBL.Modulation.AffineTail

private def massMode {ι : Type} [Fintype ι] (E : Frame ι) (i : ι) : RayL2 :=
  ((Complex.continuous_ofReal.comp (E.smooth i).continuous).memLp_of_hasCompactSupport
    ((E.compact i).comp_left (g:=Complex.ofReal) rfl)).toLp _
private theorem massMode_ae {ι : Type} [Fintype ι] (E : Frame ι) (i : ι) :
    (massMode E i : ℝ → ℂ) =ᵐ[volume] fun r => (E.test i r:ℂ) := MemLp.coeFn_toLp _
private theorem massMode_pair {ι : Type} [Fintype ι] (E : Frame ι) (i : ι) (U : RayL2)
    {u : ℝ → ℂ} (hu : (U : ℝ → ℂ) =ᵐ[volume] u) :
    ⟪massMode E i,U⟫_ℂ = ∫ r, u r*(E.test i r:ℂ) := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hu,massMode_ae E i] with r hr hd
  simp only [hr,hd,RCLike.inner_apply]
  simp
private theorem primitive_sum {ι : Type} [Fintype ι] (E : Frame ι) (z : ι → ℂ) :
    primitiveModel E z = ∑ i, z i • massMode E i := by
  apply Lp.ext
  have hs (i : ι) : (⇑(z i • massMode E i) : ℝ → ℂ) =ᵐ[volume]
      fun r => z i * (E.test i r:ℂ) := by
    filter_upwards [Lp.coeFn_smul (z i) (massMode E i),massMode_ae E i] with r hr hw
    simp [hr,hw]
  filter_upwards [primitiveModel_ae E z,
    Lp.coeFn_finsetSum (Finset.univ : Finset ι) (fun i => z i • massMode E i),
    Filter.eventually_all.mpr hs] with r h₁ h₂ h₃
  rw [h₁,h₂,massField]
  simp only [Finset.sum_apply,h₃]
private theorem orthogonal_error {ι : Type} [Fintype ι] (E : Frame ι) (u : RayL2)
    (z : ι → ℂ) (h : ∀ i, ⟪massMode E i,u⟫_ℂ=z i) (a : ι → ℂ) :
    ⟪primitiveModel E a,u-primitiveModel E z⟫_ℂ=0 := by
  rw [primitive_sum E a,sum_inner]
  apply Finset.sum_eq_zero
  intro i _
  rw [inner_smul_left,inner_sub_right,h,
    massMode_pair E i _ (primitiveModel_ae E z), tested_mass E z i,sub_self,mul_zero]
private theorem best_approximation {ι : Type} [Fintype ι] (E : Frame ι) (u : RayL2) (z : ι → ℂ)
    (h : ∀ i, ⟪massMode E i,u⟫_ℂ=z i) (a : ι → ℂ) :
    ‖u-primitiveModel E z‖≤‖u-primitiveModel E a‖ := by
  have hz := orthogonal_error E u z h z
  have ha := orthogonal_error E u z h a
  have ho : ⟪primitiveModel E z-primitiveModel E a,u-primitiveModel E z⟫_ℂ=0 := by
    rw [inner_sub_left,hz,ha,sub_zero]
  have key := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ ho
  rw [show (primitiveModel E z-primitiveModel E a)+(u-primitiveModel E z)=u-primitiveModel E a by abel] at key
  nlinarith [sq_nonneg ‖primitiveModel E z-primitiveModel E a‖,norm_nonneg (u-primitiveModel E a)]

private def wall (L : ℝ) (k : ℕ) (r : ℝ) :=
  Real.smoothTransition (1+(k:ℝ)*(L-r))

private theorem wall_smooth (L : ℝ) (k : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (wall L k) :=
  Real.smoothTransition.contDiff.comp (contDiff_const.add (contDiff_const.mul (contDiff_const.sub contDiff_id)))

private theorem wall_eventually (L r : ℝ) :
    (fun n : ℕ => wall L n r) =ᶠ[atTop] fun _ => if r≤L then (1:ℝ) else 0 := by
  by_cases h : r≤L
  · filter_upwards with n
    rw [ite_eq_left h]
    exact Real.smoothTransition.one_of_one_le (by nlinarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) n) (sub_nonneg.mpr h)])
  · obtain ⟨N,hN⟩ := exists_nat_gt (1/(r-L))
    filter_upwards [eventually_ge_atTop N] with n hn
    rw [ite_eq_right h]
    apply Real.smoothTransition.zero_of_nonpos
    have bd : 1< (n:ℝ)*(r-L) := (div_lt_iff₀ (sub_pos.mpr (lt_of_not_ge h))).mp
      (hN.trans_le (Nat.cast_le.mpr hn))
    linarith

set_option maxHeartbeats 1000000 in
private theorem cutMass {f : ℝ → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hc : HasCompactSupport f) (L : ℝ) :
    let U := fun r : ℝ => if r≤L then (f r:ℂ) else 0
    let g := fun (n : ℕ) (r : ℝ) => ((wall L n r * f r:ℝ):ℂ)
    ∃ (u : RayL2) (v : ℕ → RayL2), (u : ℝ → ℂ) =ᵐ[volume] U ∧
      (∀ n, (v n : ℝ → ℂ) =ᵐ[volume] g n) ∧ Tendsto v atTop (𝓝 u) := by
  dsimp only
  let U := fun r : ℝ => if r≤L then (f r:ℂ) else 0
  let g := fun (n : ℕ) (r : ℝ) => ((wall L n r * f r:ℝ):ℂ)
  have c (n : ℕ) : Continuous (g n) := Complex.continuous_ofReal.comp ((wall_smooth L n).continuous.mul hf.continuous)
  have gm (n : ℕ) : MemLp (g n) 2 volume :=
    (c n).memLp_of_hasCompactSupport ((show HasCompactSupport (wall L n * f) from hc.mul_left).comp_left (g:=Complex.ofReal) rfl)
  have um : MemLp U 2 volume := by
    change MemLp ((Iic L).indicator (fun r => (f r:ℂ))) 2 volume
    exact ((Complex.continuous_ofReal.comp hf.continuous).memLp_of_hasCompactSupport
      (hc.comp_left (g:=Complex.ofReal) rfl)).indicator measurableSet_Iic.nullMeasurableSet
  let u := um.toLp U
  let v := fun n => (gm n).toLp (g n)
  refine ⟨u,v,um.coeFn_toLp,fun n => (gm n).coeFn_toLp,?_⟩
  have bnd (n : ℕ) (r : ℝ) : ‖g n r-U r‖≤|f r| := by
    have w₀ : 0≤wall L n r := Real.smoothTransition.nonneg _
    have w₁ : wall L n r≤1 := Real.smoothTransition.le_one _
    by_cases h : r≤L
    · simp only [g,U,ite_eq_left h,←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
      rw [←sub_one_mul,abs_mul]
      exact mul_le_of_le_one_left (abs_nonneg _) (abs_le.mpr ⟨by linarith,by linarith⟩)
    · simp only [g,U,ite_eq_right h,sub_zero,Complex.norm_real,Real.norm_eq_abs,abs_mul,abs_of_nonneg w₀]
      exact mul_le_of_le_one_left (abs_nonneg _) w₁
  have it : Tendsto (fun n => ∫ r : ℝ, ‖g n r-U r‖^2) atTop (𝓝 0) := by
    rw [←show (∫ _ : ℝ, (0:ℝ))=0 by simp]
    have meas (n : ℕ) : AEStronglyMeasurable (fun r => ‖g n r-U r‖^2) volume :=
      ((c n).aestronglyMeasurable.sub um.aestronglyMeasurable).norm.pow 2
    have intF : Integrable (f*f) volume :=
      (hf.continuous.mul hf.continuous).integrable_of_hasCompactSupport (hc.mul_right (f':=f))
    have dom : Integrable (fun r => (f r)^2) volume := by
      have eq : (fun r => (f r)^2) = f*f := by
        funext r
        change (f r)^2 = f r*f r
        exact sq (f r)
      rw [eq]
      exact intF
    apply tendsto_integral_of_dominated_convergence (fun r => (f r)^2) meas dom
    · intro n
      filter_upwards with r
      change ‖‖g n r-U r‖^2‖ ≤ (f r)^2
      rw [Real.norm_of_nonneg (sq_nonneg _),←sq_abs (f r)]
      exact pow_le_pow_left₀ (norm_nonneg _) (bnd n r) 2
    · filter_upwards with r
      apply Tendsto.congr' _ tendsto_const_nhds
      filter_upwards [wall_eventually L r] with n hn
      by_cases h : r≤L <;> simp [g,U,hn,h]
  have sqr (n : ℕ) : ‖v n-u‖^2=∫ r : ℝ, ‖g n r-U r‖^2 := by
    rw [←real_inner_self_eq_norm_sq,L2.inner_def]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub (v n) u,(gm n).coeFn_toLp,um.coeFn_toLp] with r hr hg hu
    rw [real_inner_self_eq_norm_sq,hr]
    change ‖v n r-u r‖^2=_
    rw [hg,hu]
  rw [tendsto_iff_dist_tendsto_zero]
  have conv := Real.continuous_sqrt.continuousAt.tendsto.comp it
  simpa only [Function.comp_def,←sqr,Real.sqrt_sq (norm_nonneg _),Real.sqrt_zero,dist_eq_norm] using conv

private theorem cut_real_approx {f : ℝ → ℝ} (hf : Test f) (L : ℝ) :
    ∃ u : RayL2, (u : ℝ → ℂ) =ᵐ[volume] (fun r => if r≤L then (f r:ℂ) else 0) ∧
      ∀ ε : ℝ, 0<ε → ∀ᶠ n in atTop, ∃ a : Fin (count n) → ℂ,
        ‖primitiveModel (frame n) a-u‖<ε := by
  obtain ⟨u,v,hu,hv,conv⟩ := cutMass hf.1 hf.2.1 L
  refine ⟨u,hu,?_⟩
  intro ε he
  obtain ⟨k,hk⟩ := ((Metric.tendsto_nhds.mp conv (ε/2) (half_pos he))).exists
  let g := fun r => wall L k r*f r
  have hg : Test g :=
    ⟨(wall_smooth L k).mul hf.1,hf.2.1.mul_left,tsupport_mul_subset_right.trans hf.2.2⟩
  have ev : v k=testMass g hg := by
    apply Lp.ext
    exact (hv k).trans (testMass_ae g hg).symm
  rw [dist_eq_norm,ev] at hk
  filter_upwards [eventually_approximate_test_H1 hg (half_pos he)] with n hn
  obtain ⟨a,_,ha⟩ := hn
  refine ⟨fun i => (a i:ℂ),?_⟩
  exact (norm_sub_le_norm_sub_add_norm_sub _ (testMass g hg) _).trans_lt (by linarith)
private theorem model_complex {ι : Type} [Fintype ι] (E : Frame ι) (a b : ι → ℂ) :
    primitiveModel E (fun i => a i+Complex.I*b i) =
      primitiveModel E a + Complex.I • primitiveModel E b := by
  apply Lp.ext
  filter_upwards [primitiveModel_ae E (fun i => a i+Complex.I*b i),
    Lp.coeFn_add (primitiveModel E a) (Complex.I • primitiveModel E b),
    Lp.coeFn_smul Complex.I (primitiveModel E b),primitiveModel_ae E a,primitiveModel_ae E b] with r h₁ h₂ h₃ h₄ h₅
  rw [h₁,h₂]
  simp only [Pi.add_apply,h₃,Pi.smul_apply,smul_eq_mul,h₄,h₅,massField,Finset.mul_sum]
  rw [←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring
private theorem cut_pair_approx {f g : ℝ → ℝ} (hf : Test f) (hg : Test g) (L : ℝ) :
    ∃ u : RayL2, (u : ℝ → ℂ) =ᵐ[volume] (fun r => if r≤L then (f r:ℂ)+(g r:ℂ)*Complex.I else 0) ∧
      ∀ ε : ℝ, 0<ε → ∀ᶠ n in atTop, ∃ a : Fin (count n) → ℂ,
        ‖primitiveModel (frame n) a-u‖<ε := by
  obtain ⟨v,hv,av⟩ := cut_real_approx hf L
  obtain ⟨w,hw,aw⟩ := cut_real_approx hg L
  refine ⟨v+Complex.I • w,?_,?_⟩
  · filter_upwards [Lp.coeFn_add v (Complex.I • w), Lp.coeFn_smul Complex.I w,hv,hw] with r hr hI h₁ h₂
    rw [hr]
    simp only [Pi.add_apply,hI,Pi.smul_apply,smul_eq_mul,h₁,h₂]
    by_cases h : r≤L <;> simp [h,mul_comm]
  · intro ε he
    filter_upwards [av (ε/2) (half_pos he),aw (ε/2) (half_pos he)] with n hh₁ hh₂
    obtain ⟨a,ha⟩ := hh₁
    obtain ⟨b,hb⟩ := hh₂
    refine ⟨fun i => a i+Complex.I*b i,?_⟩
    rw [model_complex,add_sub_add_comm,←smul_sub]
    have h := norm_add_le (primitiveModel (frame n) a-v) (Complex.I • (primitiveModel (frame n) b-w))
    rw [norm_smul,Complex.norm_I,one_mul] at h
    linarith

private theorem twice_ibp_mass {P : ℝ → ℂ} {φ : ℝ → ℝ} (hP : ContDiff ℝ (⊤ : ℕ∞) P)
    (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hc : HasCompactSupport φ) :
    (∫ r : ℝ, P r*((deriv (deriv φ) r:ℝ):ℂ))=∫ r : ℝ, deriv (deriv P) r*(φ r:ℂ) := by
  have p' := (contDiff_infty_iff_deriv.mp hP).2
  have f' := (contDiff_infty_iff_deriv.mp hφ).2
  have c (u : ℝ → ℂ) (v : ℝ → ℝ) (hu : Continuous u) (hv : Continuous v) (sv : HasCompactSupport v) :
      Integrable (u*(fun r => (v r:ℂ))) :=
    (hu.mul (Complex.continuous_ofReal.comp hv)).integrable_of_hasCompactSupport
      (sv.comp_left (g:=Complex.ofReal) rfl).mul_left
  have a := integral_mul_deriv_eq_deriv_mul_of_integrable
    (fun x _ => (hP.differentiable (by simp) x).hasDerivAt)
    (fun x _ => (f'.differentiable (by simp) x).hasDerivAt.ofReal_comp)
    (c _ _ hP.continuous (f'.continuous_deriv (by simp)) hc.deriv.deriv)
    (c _ _ p'.continuous f'.continuous hc.deriv) (c _ _ hP.continuous f'.continuous hc.deriv)
  have b := integral_mul_deriv_eq_deriv_mul_of_integrable
    (fun x _ => (p'.differentiable (by simp) x).hasDerivAt)
    (fun x _ => (hφ.differentiable (by simp) x).hasDerivAt.ofReal_comp)
    (c _ _ p'.continuous f'.continuous hc.deriv)
    (c _ _ (p'.continuous_deriv (by simp)) hφ.continuous hc)
    (c _ _ p'.continuous hφ.continuous hc)
  rw [a,b,neg_neg]

private def radialDivide (P : ℝ → ℂ) (r : ℝ) : ℂ := P r / (r:ℂ)

private theorem divide_regular {P : ℝ → ℂ} (hp : Continuous P) (hc : HasCompactSupport P)
    (hs : tsupport P ⊆ Ioi 0) : Continuous (radialDivide P) ∧ HasCompactSupport (radialDivide P) := by
  constructor
  · apply continuous_iff_continuousAt.mpr
    intro r
    by_cases hr : r=0
    · subst r
      have z : (0:ℝ)∉tsupport P := fun h => (lt_irrefl (0:ℝ) (hs h))
      apply (continuousAt_const (y:=(0:ℂ))).congr_of_eventuallyEq
      filter_upwards [notMem_tsupport_iff_eventuallyEq.mp z] with y hy
      simp [radialDivide,show P y=0 from hy]
    · exact hp.continuousAt.div Complex.continuous_ofReal.continuousAt (Complex.ofReal_ne_zero.mpr hr)
  · change HasCompactSupport (P / (fun x : ℝ => (x:ℂ)))
    simp only [div_eq_mul_inv]
    exact hc.mul_right

private def massHartreeForcing (P : ℝ → ℂ) (r : ℝ) : ℂ :=
  Complex.I * (deriv (deriv P) r + (r:ℂ)*complexRadialHartreeNonlinearity (radialDivide P) r)

private theorem forcing_cont_compact {P : ℝ → ℂ} (hp : ContDiff ℝ (⊤ : ℕ∞) P) (hc : HasCompactSupport P)
    (hs : tsupport P ⊆ Ioi 0) : Continuous (massHartreeForcing P) ∧ HasCompactSupport (massHartreeForcing P) := by
  let U := radialDivide P
  obtain ⟨uc,uk⟩ := divide_regular hp.continuous hc hs
  let W := fun r : ℝ => (r:ℂ)*complexRadialHartreeNonlinearity U r
  have eq (r : ℝ) : W r=((r:ℂ)*(radialHartreePotential (fun y => ‖U y‖^4) r : ℂ)*(‖U r‖^2:ℝ))*U r := by
    unfold W complexRadialHartreeNonlinearity
    ring
  have wc : HasCompactSupport W := by
    rw [show W = (fun r : ℝ => (r:ℂ)*(radialHartreePotential (fun y => ‖U y‖^4) r : ℂ)*(‖U r‖^2:ℝ))*U from funext eq]
    exact uk.mul_left
  have hc' := uc.norm.pow 4
  have hsp : HasCompactSupport (fun r : ℝ => r^2*‖U r‖^4) :=
    (uk.norm.comp_left (g:=fun x : ℝ => x^4) (by norm_num)).mul_left
  obtain ⟨B,b⟩ := hsp.exists_bound_of_continuous ((continuous_id.pow 2).mul hc')
  have hW : Continuous W := by
    apply continuous_iff_continuousAt.mpr
    intro r
    by_cases hr : 0<r
    · have pc := QuadraticContinuousPotential.true_potential_continuousAt (C:=B) hr hc'.measurable
        (fun _ _ => hc'.continuousAt) (fun y _ => b y)
      rw [show W = fun r : ℝ => ((r:ℂ)*(radialHartreePotential (fun y => ‖U y‖^4) r : ℂ)*(‖U r‖^2:ℝ))*U r from funext eq]
      exact (((Complex.continuous_ofReal.continuousAt.mul
        (Complex.continuous_ofReal.continuousAt.comp pc)).mul
        (Complex.continuous_ofReal.continuousAt.comp (uc.norm.pow 2).continuousAt)).mul uc.continuousAt)
    · have z : r∉tsupport P := fun h => hr (hs h)
      apply (continuousAt_const (y:=(0:ℂ))).congr_of_eventuallyEq
      filter_upwards [notMem_tsupport_iff_eventuallyEq.mp z] with y hy
      rw [eq]
      simp only [U,radialDivide,show P y=0 from hy,zero_div,mul_zero]
  have p' := (contDiff_infty_iff_deriv.mp hp).2
  exact ⟨continuous_const.mul ((p'.continuous_deriv (by simp)).add hW),
    (hc.deriv.deriv.add wc).mul_left⟩

private theorem normal_equations {ι : Type} [Fintype ι] (E : Frame ι) (z : ι → ℂ)
    {P : ℝ → ℂ} (hp : ContDiff ℝ (⊤ : ℕ∞) P) (hc : HasCompactSupport P)
    (hs : tsupport P ⊆ Ioi 0) (hz : massField E z=P) (j : ι) :
    (∫ r : ℝ, massHartreeForcing P r*(E.test j r:ℂ))=rhs E z j := by
  have field_repr : field E z=radialDivide P := by funext r; rw [field_eq,hz]; rfl
  have force_c := (forcing_cont_compact hp hc hs).1
  have p' := (contDiff_infty_iff_deriv.mp hp).2
  let W := fun r : ℝ => (r:ℂ)*complexRadialHartreeNonlinearity (radialDivide P) r
  have wrep : W = fun r : ℝ => (-Complex.I)*massHartreeForcing P r-deriv (deriv P) r := by
    funext r
    change W r = (-Complex.I)*(Complex.I*(deriv (deriv P) r+W r))-deriv (deriv P) r
    rw [←mul_assoc,neg_mul,Complex.I_mul_I,neg_neg,one_mul]
    ring
  have wcont : Continuous W := by rw [wrep]; exact (continuous_const.mul force_c).sub (p'.continuous_deriv (by simp))
  let φ := E.test j
  have cf (a : ℝ → ℂ) (b : ℝ → ℝ) (ca : Continuous a) (cb : Continuous b) (sb : HasCompactSupport b) :
      Integrable (fun r => a r*(b r:ℂ)) :=
    (ca.mul (Complex.continuous_ofReal.comp cb)).integrable_of_hasCompactSupport
      (sb.comp_left (g:=Complex.ofReal) rfl).mul_left
  have φ' := (contDiff_infty_iff_deriv.mp (E.smooth j)).2
  have ii₁ := cf _ _ hp.continuous (φ'.continuous_deriv (by simp)) (E.compact j).deriv.deriv
  have ii₂ := cf _ _ (p'.continuous_deriv (by simp)) (E.smooth j).continuous (E.compact j)
  have iW := cf W _ wcont (E.smooth j).continuous (E.compact j)
  have e (r : ℝ) : massHartreeForcing P r*(φ r:ℂ) =
      Complex.I * (deriv (deriv P) r*(φ r:ℂ) + W r*(φ r:ℂ)) := by
    unfold massHartreeForcing W; ring
  rw [projected_equation,hz,field_repr]
  change (∫ r : ℝ, massHartreeForcing P r*(φ r:ℂ))=Complex.I*(∫ r : ℝ,
    P r*((deriv (deriv φ) r:ℝ):ℂ) + W r*(φ r:ℂ))
  simp_rw [e]
  rw [integral_const_mul,integral_add ii₂ iW,integral_add ii₁ iW,
    twice_ibp_mass hp (E.smooth j) (E.compact j)]

private theorem second_synthesis {ι : Type} [Fintype ι] (E : Frame ι) (z : ι → ℂ) (r : ℝ) :
    deriv (deriv (massField E z)) r=∑ i, z i*((deriv (deriv (E.test i)) r : ℝ):ℂ) := by
  have first (r : ℝ) : deriv (massField E z) r=∑ i, z i*((deriv (E.test i) r:ℝ):ℂ) := by
    apply HasDerivAt.deriv
    exact HasDerivAt.fun_sum (u:=Finset.univ) (fun i _ =>
      (((E.smooth i).differentiable (by simp) r).hasDerivAt.ofReal_comp.const_mul _))
  rw [show deriv (massField E z) = fun r => ∑ i, z i*((deriv (E.test i) r:ℝ):ℂ) from funext first]
  apply HasDerivAt.deriv
  apply HasDerivAt.fun_sum
  intro i _
  have sm := (contDiff_infty_iff_deriv.mp (E.smooth i)).2
  exact (sm.differentiable (by simp) r).hasDerivAt.ofReal_comp.const_mul _

private theorem integral_cut_work (u e : RayL2) (P D : ℝ → ℂ) {L : ℝ} (hL : 0≤L)
    (hu : (u : ℝ → ℂ) =ᵐ[volume] fun r => if r≤L then P r else 0)
    (he : (e : ℝ → ℂ) =ᵐ[volume] D) (hz : ∀ r≤0, P r=0) :
    (∫ r in (0:ℝ)..L,(star (P r)*D r).re)= (⟪u,e⟫_ℂ).re := by
  change _ = RCLike.re (⟪u,e⟫_ℂ)
  rw [L2.inner_def,←integral_re (L2.integrable_inner (𝕜:=ℂ) u e),intervalIntegral.integral_of_le hL,
    ←integral_indicator measurableSet_Ioc]
  apply integral_congr_ae
  filter_upwards [hu,he] with r hr₁ hr₂
  rw [hr₁,hr₂]
  by_cases h : r∈Ioc 0 L
  · simp [indicator_of_mem h,ite_eq_left h.2,RCLike.inner_apply,mul_comm]
  · rw [indicator_of_notMem h]
    by_cases hr : r≤L
    · have r₀ : r≤0 := le_of_not_gt (fun hr' => h ⟨hr',hr⟩)
      simp [hr,hz r r₀]
    · simp [hr]

private theorem fixed_residual (n : ℕ) (τ : ℝ) (z : Fin (count n) → ℂ) {P : ℝ → ℂ}
    (hz : massField (frame n) z=P) (zero : P 0=0) (r : ℝ) :
    orbitResidual n τ z τ r=massField (frame n) (rhs (frame n) z) r-massHartreeForcing P r := by
  have field_repr : field (frame n) z=radialDivide P := by funext x; rw [field_eq,hz]; rfl
  have term : orbitField n τ z τ r=P r := by
    rw [orbitField,orbit,coordinate_start,primitive_model,hz]
  have row : (r:ℂ)*radialDivide P r=P r := by
    by_cases h : r=0
    · simp [h,zero,radialDivide]
    · unfold radialDivide
      field_simp [Complex.ofReal_ne_zero.mpr h]
  simp only [orbitResidual,projectionResidual,orbitPotential,synthesis,coordinate_start,term,field_repr]
  rw [←second_synthesis,hz]
  unfold massHartreeForcing complexRadialHartreeNonlinearity
  rw [Complex.ofReal_mul]
  change _ = massField (frame n) (rhs (frame n) z) r -
    Complex.I*(deriv (deriv P) r+(r:ℂ)*(_*(‖radialDivide P r‖^2:ℝ)*radialDivide P r))
  generalize (radialHartreePotential (fun y => ‖radialDivide P y‖^4) r : ℂ) = V
  generalize ((‖radialDivide P r‖^2:ℝ):ℂ) = A
  change massField (frame n) (rhs (frame n) z) r - Complex.I * deriv (deriv P) r -
    Complex.I*(V*A)*P r = _
  linear_combination Complex.I*V*A*row

set_option maxHeartbeats 1000000 in
theorem eventually_effective_flux_at_fixed_pair {f g : ℝ → ℝ} (hf : Test f) (hg : Test g)
    {L ε : ℝ} (hL : 0<L) (hε : 0<ε) (τ : ℝ) :
    ∀ᶠ n in atTop, ∀ z : Fin (count n) → ℂ,
      massField (frame n) z=(fun r => (f r:ℂ)+(g r:ℂ)*Complex.I) →
      |effectiveFlux (orbitField n τ z) (orbitResidual n τ z) τ L-current (orbitField n τ z) τ L|<ε := by
  let P := fun r : ℝ => (f r:ℂ)+(g r:ℂ)*Complex.I
  have hP : ContDiff ℝ (⊤ : ℕ∞) P :=
    (Complex.ofRealCLM.contDiff.comp hf.1).add ((Complex.ofRealCLM.contDiff.comp hg.1).mul contDiff_const)
  have cP : HasCompactSupport P := (hf.2.1.comp_left (g:=Complex.ofReal) rfl).add
    (show HasCompactSupport ((fun r : ℝ => (g r:ℂ)) * fun _ => Complex.I) from
      (hg.2.1.comp_left (g:=Complex.ofReal) rfl).mul_right)
  have sP : tsupport P ⊆ Ioi 0 := by
    intro r hr
    by_contra h
    have a := notMem_tsupport_iff_eventuallyEq.mp (fun h' => h (hf.2.2 h'))
    have b := notMem_tsupport_iff_eventuallyEq.mp (fun h' => h (hg.2.2 h'))
    apply (notMem_tsupport_iff_eventuallyEq (f:=P)).mpr ?_ hr
    filter_upwards [a,b] with x h₁ h₂
    simp [P,show f x=0 from h₁,show g x=0 from h₂]
  have zP (r : ℝ) (hr : r≤0) : P r=0 :=
    image_eq_zero_of_notMem_tsupport (fun h => (not_lt_of_ge hr) (sP h))
  obtain ⟨fc,fs⟩ := forcing_cont_compact hP cP sP
  let G := (fc.memLp_of_hasCompactSupport fs : MemLp (massHartreeForcing P) 2 volume).toLp _
  have hG : (G : ℝ → ℂ) =ᵐ[volume] massHartreeForcing P := MemLp.coeFn_toLp _
  obtain ⟨u,hu,good⟩ := cut_pair_approx hf hg L
  have pos : 0<‖G‖+1 := by positivity
  filter_upwards [good (ε/(‖G‖+1)) (div_pos hε pos)] with n hn
  obtain ⟨a,ha⟩ := hn
  intro z hz
  let d := rhs (frame n) z
  let e := G-primitiveModel (frame n) d
  have hproj (i) : ⟪massMode (frame n) i,G⟫_ℂ=d i :=
    (massMode_pair _ _ _ hG).trans (normal_equations _ z hP cP sP hz i)
  have ortho := orthogonal_error (frame n) G d hproj a
  have bd : ‖e‖≤‖G‖ := by
    have m := best_approximation (frame n) G d hproj (fun _ => 0)
    have ez : primitiveModel (frame n) (fun _ => 0)=0 := by
      rw [primitive_sum]
      simp
    simpa only [ez,sub_zero] using m
  have step : ‖⟪u,e⟫_ℂ‖<ε := by
    have hi : ⟪u-primitiveModel (frame n) a,e⟫_ℂ=⟪u,e⟫_ℂ := by rw [inner_sub_left,ortho,sub_zero]
    rw [←hi]
    apply (norm_inner_le_norm _ _).trans_lt
    rw [norm_sub_rev] at ha
    calc
      _ ≤ ‖u-primitiveModel (frame n) a‖*(‖G‖+1) :=
        mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg _)
      _ < (ε/(‖G‖+1))*(‖G‖+1) := mul_lt_mul_of_pos_right ha pos
      _ = ε := div_mul_cancel₀ _ pos.ne'
  have term : orbitField n τ z τ = P := by
    funext r
    rw [orbitField,orbit,coordinate_start,primitive_model,hz]
  have residual : (e : ℝ → ℂ) =ᵐ[volume] fun r => -orbitResidual n τ z τ r := by
    filter_upwards [Lp.coeFn_sub G (primitiveModel (frame n) d),hG,primitiveModel_ae (frame n) d] with r hr ha hb
    rw [show e r=_ from hr,Pi.sub_apply,ha,hb,fixed_residual n τ z hz (zP _ le_rfl)]
    change _= -(massField (frame n) d r - massHartreeForcing P r)
    abel
  have work := integral_cut_work u e P _ hL.le hu residual zP
  simp only [mul_neg,Complex.neg_re,intervalIntegral.integral_neg] at work
  have origin : current (orbitField n τ z) τ 0=0 := by simp [current,term,zP 0 le_rfl]
  rw [effectiveFlux,origin,sub_zero,term,show ∀ a b : ℝ, a-b-a= -b by intros; ring,work]
  exact (Complex.abs_re_le_norm _).trans_lt step

/-- Every fixed complex pair from the dense test family is represented
in each sufficiently large frame, with its actual projected endpoint
mass flux converging to its physical current. -/
theorem eventually_represented_with_effective_flux (i j : ℕ) {L ε : ℝ} (hL : 0<L) (hε : 0<ε) (τ : ℝ) :
    ∀ᶠ n in atTop, ∃ z : Fin (count n) → ℂ,
      massField (frame n) z=(fun r => (family i r:ℂ)+(family j r:ℂ)*Complex.I) ∧
      |effectiveFlux (orbitField n τ z) (orbitResidual n τ z) τ L-current (orbitField n τ z) τ L|<ε := by
  filter_upwards [eventually_gt_atTop i,eventually_gt_atTop j,
    eventually_effective_flux_at_fixed_pair (family_test i) (family_test j) hL hε τ] with n hi hj hflux
  obtain ⟨a,ea⟩ := represented n ⟨i,hi⟩
  obtain ⟨b,eb⟩ := represented n ⟨j,hj⟩
  let z := fun k => (a k:ℂ)+(b k:ℂ)*Complex.I
  have eq : massField (frame n) z=fun r => (family i r:ℂ)+(family j r:ℂ)*Complex.I := by
    funext r
    dsimp only [massField,z]
    rw [ea r,eb r]
    push_cast
    rw [Finset.sum_mul]
    simp only [add_mul,Finset.sum_add_distrib]
    congr 1
    exact Finset.sum_congr rfl (fun k _ => by ring)
  exact ⟨z,eq,hflux z eq⟩
#print axioms eventually_represented_with_effective_flux

#print axioms eventually_effective_flux_at_fixed_pair
end HBL.TypeIIDynamicSelection.GalerkinTerminalEffectiveFlux
