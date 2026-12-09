import HBL.TypeIIDynamicSelection.GalerkinTerminalCalibration

/-! One sequence of canonical tests approximates both the terminal
observables and the energy norm of a prescribed pair of annular tests. -/
noncomputable section
open MeasureTheory Set Filter
open scoped Topology
namespace HBL.TypeIIDynamicSelection.AnnularJetEnergyDensity
open TerminalMassRigidity QuadraticGalerkinHierarchy QuadraticGalerkinTests
open QuadraticGalerkinEnergyDensity DynamicMassRadius

theorem approx_energy_jet {f : ℝ → ℝ} (hf : Test f) {ε : ℝ} (hε : 0 < ε) :
    ∃ j : ℕ, (∀ r, |family j r - f r| ≤ ε) ∧
      (∀ r, |deriv (family j) r - deriv f r| ≤ ε) ∧
      ‖smoothRay (family j) (family_test j) - smoothRay f hf‖ ≤ ε := by
  obtain ⟨k,hk,ap⟩ := dense_tests hf
  obtain ⟨C,hC,bd⟩ := energy_window_modulus k
  have hu : 0 < upper k := by unfold upper; positivity
  let d := ε / (upper k+C+1)
  have hden : 0 < upper k+C+1 := by linarith
  have hd : 0 < d := div_pos hε hden
  have eq : d*(upper k+C+1)=ε := div_mul_cancel₀ _ hden.ne'
  have mulbound {b : ℝ} (hb : b ≤ upper k+C+1) : d*b ≤ ε :=
    eq ▸ mul_le_mul_of_nonneg_left hb hd.le
  have small : d ≤ ε := by simpa only [mul_one] using mulbound (b:=1) (by linarith)
  obtain ⟨j,hj,jet⟩ := ap d hd
  have far {g : ℝ → ℝ} {x : ℝ} (hg : tsupport g ⊆ QuadraticGalerkinTests.window k)
      (hx : x ∉ QuadraticGalerkinTests.window k) : x ∉ tsupport g := fun e => hx (hg e)
  refine ⟨j,?_,?_,?_⟩
  · intro r
    by_cases h : r ∈ QuadraticGalerkinTests.window k
    · rw [abs_sub_comm]
      exact ((jet r h).1).trans small
    · rw [image_eq_zero_of_notMem_tsupport (far hj h),image_eq_zero_of_notMem_tsupport (far hk h),
          sub_zero,abs_zero]
      exact hε.le
  · intro r
    by_cases h : r ∈ QuadraticGalerkinTests.window k
    · rw [abs_sub_comm]
      exact (derivative_bound hf (family_test j) hk hj hd.le (fun x hx => (jet x hx).2) r h).trans
        (mulbound (by linarith))
    · rw [deriv_of_notMem_tsupport (far hj h),deriv_of_notMem_tsupport (far hk h),sub_zero,abs_zero]
      exact hε.le
  · rw [norm_sub_rev]
    exact (bd hf (family_test j) hk hj hd.le (fun x hx => (jet x hx).2)).trans
      (mulbound (by linarith))

theorem component_sequence {g : ℝ → ℝ} (hg : Test g) :
    ∃ j : ℕ → ℕ, (∀ r, Tendsto (fun n => family (j n) r) atTop (𝓝 (g r))) ∧
      (∀ r, Tendsto (fun n => deriv (family (j n)) r) atTop (𝓝 (deriv g r))) ∧
      (∀ n r, |family (j n) r| ≤ 1+|g r|) ∧
      Tendsto (fun n => smoothRay (family (j n)) (family_test (j n))) atTop (𝓝 (smoothRay g hg)) := by
  let ε (n : ℕ) := 1/((n:ℝ)+1)
  have pos (n : ℕ) : 0<ε n := by dsimp [ε]; positivity
  have small : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose j V D E using fun n => approx_energy_jet hg (pos n)
  have cv {X : Type} [SeminormedAddCommGroup X] {v : ℕ → X} {x : X}
      (h : ∀ n, ‖v n-x‖ ≤ ε n) : Tendsto v atTop (𝓝 x) :=
    tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _ => norm_nonneg _) h small)
  refine ⟨j,fun r => cv (fun n => ?_),fun r => cv (fun n => ?_),?_,cv E⟩
  · exact (V n r : |family (j n) r-g r|≤_)
  · exact (D n r : |deriv (family (j n)) r-deriv g r|≤_)
  · intro n r
    have hε : ε n ≤ 1 := by unfold ε; rw [div_le_one (by positivity)]; linarith only [Nat.cast_nonneg (α:=ℝ) n]
    have h := abs_add_le (family (j n) r-g r) (g r)
    simp only [sub_add_cancel] at h
    linarith [V n r]

private theorem pair_deriv {a b : ℝ → ℝ} {r : ℝ} (ha : DifferentiableAt ℝ a r) (hb : DifferentiableAt ℝ b r) :
    deriv (modelPair a b) r = ((deriv a r : ℝ):ℂ)+((deriv b r : ℝ):ℂ)*Complex.I :=
  (ha.hasDerivAt.ofReal_comp.add (hb.hasDerivAt.ofReal_comp.mul_const Complex.I)).deriv

theorem observations_with_strong_energy {a b : ℝ → ℝ} (ha : Test a) (hb : Test b) (K l : ℝ) (hl : 0<l) :
    ∃ i j : ℕ → ℕ, let P := fun n => modelPair (family (i n)) (family (j n))
      let F := modelPair a b
      Tendsto (fun n => massInside (fun _ => P n) 0 l) atTop (𝓝 (massInside (fun _ => F) 0 l)) ∧
      Tendsto (fun n => current (fun _ => P n) 0 l) atTop (𝓝 (current (fun _ => F) 0 l)) ∧
      Tendsto (fun n => transverse K (fun _ => P n) 0 l) atTop (𝓝 (transverse K (fun _ => F) 0 l)) ∧
      Tendsto (fun n => ∫r in (5:ℝ)..6, ‖P n r‖^2) atTop (𝓝 (∫r in (5:ℝ)..6, ‖F r‖^2)) ∧
      Tendsto (fun n => smoothRay (family (i n)) (family_test (i n))) atTop (𝓝 (smoothRay a ha)) ∧
      Tendsto (fun n => smoothRay (family (j n)) (family_test (j n))) atTop (𝓝 (smoothRay b hb)) := by
  obtain ⟨i,vi,di,bi,ei⟩ := component_sequence ha
  obtain ⟨j,vj,dj,bj,ej⟩ := component_sequence hb
  let P := fun n => modelPair (family (i n)) (family (j n))
  let F := modelPair a b
  have val (r : ℝ) : Tendsto (fun n => P n r) atTop (𝓝 (F r)) := by
    exact ((Complex.continuous_ofReal.tendsto _).comp (vi r)).add (((Complex.continuous_ofReal.tendsto _).comp (vj r)).mul_const _)
  have jet : Tendsto (fun n => deriv (P n) l) atTop (𝓝 (deriv F l)) := by
    change Tendsto _ _ (𝓝 (deriv (modelPair a b) l))
    rw [pair_deriv (ha.1.differentiable (by simp) l) (hb.1.differentiable (by simp) l)]
    have e (n : ℕ) : deriv (P n) l=_ := pair_deriv ((family_test (i n)).1.differentiable (by simp) l)
      ((family_test (j n)).1.differentiable (by simp) l)
    simp_rw [e]
    exact ((Complex.continuous_ofReal.tendsto _).comp (di l)).add (((Complex.continuous_ofReal.tendsto _).comp (dj l)).mul_const _)
  have cp (n : ℕ) : Continuous (P n) :=
    (Complex.continuous_ofReal.comp (family_test (i n)).1.continuous).add
      ((Complex.continuous_ofReal.comp (family_test (j n)).1.continuous).mul continuous_const)
  have localMass (a₀ b₀ : ℝ) (hab : a₀≤b₀) :
      Tendsto (fun n => ∫r in a₀..b₀, ‖P n r‖^2) atTop (𝓝 (∫r in a₀..b₀, ‖F r‖^2)) := by
    simp only [intervalIntegral.integral_of_le hab]
    let D := fun r => (2+|a r|+|b r|)^2
    have cd : Continuous D := ((continuous_const.add ha.1.continuous.abs).add hb.1.continuous.abs).pow 2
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
    · filter_upwards with r
      exact (val r).norm.pow 2
  refine ⟨i,j,localMass 0 l hl.le,?_,?_,localMass 5 6 (by norm_num),ei,ej⟩
  · exact Complex.continuous_im.continuousAt.tendsto.comp ((val l).star.mul jet)
  · exact tendsto_const_nhds.sub ((val l).norm.pow 2)

theorem observations_with_energy {a b : ℝ → ℝ} (ha : Test a) (hb : Test b) (K l : ℝ) (hl : 0<l) :
    ∃ i j : ℕ → ℕ, let P := fun n => modelPair (family (i n)) (family (j n))
      let F := modelPair a b
      Tendsto (fun n => massInside (fun _ => P n) 0 l) atTop (𝓝 (massInside (fun _ => F) 0 l)) ∧
      Tendsto (fun n => current (fun _ => P n) 0 l) atTop (𝓝 (current (fun _ => F) 0 l)) ∧
      Tendsto (fun n => transverse K (fun _ => P n) 0 l) atTop (𝓝 (transverse K (fun _ => F) 0 l)) ∧
      Tendsto (fun n => ∫r in (5:ℝ)..6, ‖P n r‖^2) atTop (𝓝 (∫r in (5:ℝ)..6, ‖F r‖^2)) ∧
      Tendsto (fun n => ‖smoothRay (family (i n)) (family_test (i n))‖ +
        ‖smoothRay (family (j n)) (family_test (j n))‖) atTop (𝓝 (‖smoothRay a ha‖+‖smoothRay b hb‖)) := by
  obtain ⟨i,j,M,J,D,S,A,B⟩ := observations_with_strong_energy ha hb K l hl
  exact ⟨i,j,M,J,D,S,A.norm.add B.norm⟩

#print axioms observations_with_strong_energy
#print axioms approx_energy_jet
#print axioms observations_with_energy
end HBL.TypeIIDynamicSelection.AnnularJetEnergyDensity
