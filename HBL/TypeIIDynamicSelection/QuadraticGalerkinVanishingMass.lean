import HBL.TypeIIDynamicSelection.QuadraticGalerkinGroundCutoff
import HBL.TypeIIDynamicSelection.QuadraticGalerkinJointDensity

/-! A cut ground state may concentrate in critical energy while its actual
physical mass vanishes. The cut is chosen slowly enough for each prescribed
sequence of inverse lengths, then realized in the fixed Galerkin hierarchy. -/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology BigOperators
namespace HBL.TypeIIDynamicSelection.QuadraticGalerkinVanishingMass
open TerminalMassRigidity QuadraticCriticalDilation QuadraticBubbleCoordinate
open QuadraticGalerkinTests QuadraticGalerkinHierarchy QuadraticGalerkinEnergyDensity
open QuadraticGalerkinGroundCutoff QuadraticGalerkinFlow QuadraticGalerkinODE QuadraticGalerkinJointDensity

def scaled (l : ℝ) (φ : ℝ → ℝ) (r : ℝ) := (Real.sqrt l)⁻¹*φ (l*r)

theorem scaled_test {l : ℝ} (hl : 0<l) {φ : ℝ → ℝ} (h : Test φ) : Test (scaled l φ) := by
  obtain ⟨j,hj⟩ := test_window h
  have support : tsupport (scaled l φ) ⊆ Icc (lower j/l) (upper j/l) := by
    apply closure_minimal _ isClosed_Icc
    intro r hr
    have non : φ (l*r)≠0 := fun e => hr (by simp [scaled,e])
    have hmem := hj (subset_tsupport φ non)
    refine ⟨(div_le_iff₀ hl).2 ?_,(le_div_iff₀ hl).2 ?_⟩
    · simpa only [mul_comm r l] using hmem.1
    · simpa only [mul_comm r l] using hmem.2
  exact ⟨contDiff_const.mul (h.1.comp (contDiff_const.mul contDiff_id)),
    isCompact_Icc.of_isClosed_subset (isClosed_tsupport _) support,
    fun r hr => (div_pos (lower_pos j) hl).trans_le (support hr).1⟩

private theorem preserve {l : ℝ} (hl : 0<l) :
    Measure.QuasiMeasurePreserving (fun r : ℝ => l*r) volume volume :=
  ⟨measurable_const.mul measurable_id,by rw [Real.map_volume_mul_left hl.ne']; exact Measure.smul_absolutelyContinuous⟩

theorem scaled_energy {l : ℝ} (hl : 0<l) {φ : ℝ → ℝ} (h : Test φ) :
    smoothRay (scaled l φ) (scaled_test hl h) = dilate l hl (smoothRay φ h) := by
  apply Lp.ext
  filter_upwards [smoothRay_ae (scaled l φ) (scaled_test hl h),dilate_ae hl (smoothRay φ h),
    (preserve hl).tendsto_ae (smoothRay_ae φ h)] with r hs hd ha
  rw [hs,hd,ha,Complex.real_smul,←Complex.ofReal_mul]
  congr 1
  have jd : HasDerivAt (scaled l φ) ((Real.sqrt l)⁻¹*(deriv φ (l*r)*l)) r := by
    apply HasDerivAt.const_mul
    apply (h.1.differentiable (by simp) _).hasDerivAt.comp
    simpa using (hasDerivAt_id r).const_mul l
  rw [jd.deriv]
  field_simp [(Real.sqrt_pos.mpr hl).ne']
  rw [Real.sq_sqrt hl.le]

private theorem dilate_one (q : RayL2) : dilate 1 zero_lt_one q=q := by
  apply Lp.ext
  filter_upwards [dilate_ae zero_lt_one q] with r hr
  simpa only [Real.sqrt_one,one_mul,one_smul] using hr

private theorem dilate_sub {l : ℝ} (hl : 0<l) (v w : RayL2) :
    dilate l hl (v-w)=dilate l hl v-dilate l hl w := by
  apply Lp.ext
  filter_upwards [dilate_ae hl (v-w),dilate_ae hl v,dilate_ae hl w,
    Lp.coeFn_sub (dilate l hl v) (dilate l hl w),(preserve hl).tendsto_ae (Lp.coeFn_sub v w)]
    with r hd hv hw hs hbase
  change (v-w) (l*r)=v (l*r)-w (l*r) at hbase
  simp only [hd,hs,Pi.sub_apply,hv,hw,hbase,smul_sub]

theorem scaled_error {l : ℝ} (hl : 0<l) {φ : ℝ → ℝ} (h : Test φ) :
    ‖smoothRay (scaled l φ) (scaled_test hl h)-ground hl‖ =
    ‖smoothRay φ h-ground (l:=1) zero_lt_one‖ := by
  have sc : ground hl=dilate l hl (ground (l:=1) zero_lt_one) := by unfold ground; rw [dilate_one]
  rw [scaled_energy hl h,sc,← dilate_sub hl,dilate_isometry]

theorem scaled_mass {l : ℝ} (hl : 0<l) (φ : ℝ → ℝ) :
    (∫ r, (scaled l φ r)^2)=l⁻¹^2*(∫r, (φ r)^2) := by
  unfold scaled
  simp only [mul_pow,inv_pow,Real.sq_sqrt hl.le,integral_const_mul,
    Measure.integral_comp_mul_left (fun x : ℝ => (φ x)^2) l,abs_of_pos (inv_pos.mpr hl),smul_eq_mul]
  ring

/-- The selected truncation depth tends to infinity, but the physical unit
mass of the retained cut is eventually no larger than the inverse scale. -/
private theorem slow_index (cost : ℕ → ℝ) {l : ℕ → ℝ} (hl : Tendsto l atTop atTop) (K : ℕ) :
    ∃ j : ℕ → ℕ, (∀ n, K≤j n) ∧ Tendsto j atTop atTop ∧ ∀ᶠ n in atTop, cost (j n)≤l n := by
  classical
  let S (n : ℕ) := (Finset.range (n+1)).filter (fun i => cost i≤l n)
  let j (n : ℕ) := max K ((S n).sup id)
  have mem (i : ℕ) : ∀ᶠ n in atTop, i∈S n := by
    filter_upwards [eventually_ge_atTop i,hl.eventually_ge_atTop (cost i)] with n hn hc
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hn),hc⟩
  refine ⟨j,fun _ => le_max_left _ _,tendsto_atTop.mpr (fun i => ?_),?_⟩
  · filter_upwards [mem i] with n hn
    exact (Finset.le_sup (f:=id) hn).trans (le_max_right _ _)
  · filter_upwards [mem K] with n hn
    have hk : K≤(S n).sup id := Finset.le_sup (f:=id) hn
    obtain ⟨i,hi,eq⟩ := Finset.exists_mem_eq_sup (S n) ⟨K,hn⟩ id
    change cost (max K ((S n).sup id))≤_
    rw [max_eq_right hk,eq]
    exact (Finset.mem_filter.mp hi).2

/-- A genuinely concentrating, finite-mass Galerkin core. The critical
error and the physical mass both converge to zero. An absolute tolerance
and a lower bound on the resolution may be imposed at every index. -/
theorem vanishing_mass_data
    {l : ℕ → ℝ} (hp : ∀ n, 0<l n) (hl : Tendsto l atTop atTop) (N : ℕ → ℕ) {η : ℝ} (hη : 0<η) :
    ∃ m : ℕ → ℕ, StrictMono m ∧ (∀ n, N n≤m n) ∧ ∃ x : ∀ n, Fin (count (m n)) → ℝ,
      (∀ n, ‖model (frame (m n)) (fun i => (x n i:ℂ))-ground (hp n)‖<η) ∧
      Tendsto (fun n => ‖model (frame (m n)) (fun i => (x n i:ℂ))-ground (hp n)‖) atTop (𝓝 0) ∧
      Tendsto (fun n => mass (fun i => (x n i:ℂ))) atTop (𝓝 0) := by
  let φ := profile 1
  let cost (j : ℕ) := ∫ r, (φ j r)^2
  let err (j : ℕ) := ‖smoothRay (φ j) (profile_test 1 j)-ground (l:=1) zero_lt_one‖
  have converge : Tendsto err atTop (𝓝 0) := cutoff_converges zero_lt_one
  obtain ⟨K,hK⟩ := eventually_atTop.mp (converge.eventually_lt_const (show 0<η/4 by linarith))
  obtain ⟨j,jbound,jinf,jcost⟩ := slow_index cost hl K
  let f (n : ℕ) := scaled (l n) (φ (j n))
  have test (n : ℕ) : Test (f n) := scaled_test (hp n) (profile_test _ _)
  have energy (n : ℕ) : ‖smoothRay (f n) (test n)-ground (hp n)‖=err (j n) :=
    scaled_error (hp n) (profile_test _ _)
  let costN (n : ℕ) := ∫ r, (f n r)^2
  have sc (n : ℕ) : costN n=(l n)⁻¹^2*cost (j n) := scaled_mass (hp n) _
  have mass_limit : Tendsto costN atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun _ => integral_nonneg (fun _ => sq_nonneg _)) ?_
      (tendsto_inv_atTop_zero.comp hl)
    filter_upwards [jcost] with n hn
    rw [sc]
    calc (l n)⁻¹^2*cost (j n) ≤ (l n)⁻¹^2*l n := mul_le_mul_of_nonneg_left hn (sq_nonneg _)
         _ = (l n)⁻¹ := by field_simp [(hp n).ne']
  let tol (n : ℕ) := min (η/4) (1/((n:ℝ)+1))
  have tp (n : ℕ) : 0<tol n := lt_min (by linarith) (by positivity)
  have tl : Tendsto tol atTop (𝓝 0) := squeeze_zero (fun n => (tp n).le) (fun _ => min_le_right _ _)
    tendsto_one_div_add_atTop_nhds_zero_nat
  choose k hk using (fun n => eventually_atTop.mp (eventually_approximate_test_real_mass (test n) (tp n)))
  let m : ℕ → ℕ := Nat.rec (max (k 0) (N 0)) (fun n a => max (a+1) (max (k (n+1)) (N (n+1))))
  have mono : StrictMono m := strictMono_nat_of_lt_succ (fun n => (Nat.lt_succ_self (m n)).trans_le (le_max_left _ _))
  have depth (n : ℕ) : max (k n) (N n)≤m n := by
    cases n with
    | zero => rfl
    | succ n => exact le_max_right _ _
  choose x he hm using fun n => hk n (m n) ((le_max_left _ _).trans (depth n))
  let u (n : ℕ) := model (frame (m n)) (fun i => (x n i:ℂ))
  have bd (n : ℕ) : ‖u n-ground (hp n)‖ < tol n + err (j n) := by
    apply (norm_sub_le_norm_sub_add_norm_sub _ (smoothRay (f n) (test n)) _).trans_lt
    rw [energy n]
    exact add_lt_add_of_lt_of_le (he n) le_rfl
  refine ⟨m,mono,fun n => (le_max_right _ _).trans (depth n),x,?_,?_,?_⟩
  · intro n
    have a := bd n
    have b : tol n≤η/4 := min_le_left _ _
    linarith [hK _ (jbound n)]
  · exact squeeze_zero (fun _ => norm_nonneg _) (fun n => (bd n).le)
      (by simpa only [Function.comp_def,zero_add] using tl.add (converge.comp jinf))
  · have sqroot : Tendsto (fun n => Real.sqrt (mass (fun i => (x n i:ℂ)))) atTop (𝓝 0) :=
      squeeze_zero (fun _ => Real.sqrt_nonneg _) (fun n => (hm n).le)
        (by simpa only [Real.sqrt_zero,add_zero] using mass_limit.sqrt.add tl)
    have mz (n : ℕ) : 0≤mass (fun i => (x n i:ℂ)) := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
    simpa only [Real.sq_sqrt (mz _),zero_pow (by decide : 2≠0)] using sqroot.pow 2

#print axioms vanishing_mass_data
#print axioms scaled_mass
#print axioms scaled_error
end HBL.TypeIIDynamicSelection.QuadraticGalerkinVanishingMass
