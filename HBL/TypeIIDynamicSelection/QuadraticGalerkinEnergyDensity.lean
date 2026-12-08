import HBL.TypeIIDynamicSelection.QuadraticGalerkinHierarchy

/-! Approximation in the energy norm by the same nested frames that drive
the exact finite-dimensional Hartree evolution. -/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff BigOperators
namespace HBL.TypeIIDynamicSelection.QuadraticGalerkinEnergyDensity
open TerminalMassRigidity QuadraticGalerkinTests QuadraticGalerkinHierarchy QuadraticGalerkinFlow

private theorem dmem (φ : ℝ → ℝ) (h : Test φ) :
    MemLp (fun r => ((deriv φ r:ℝ):ℂ)) 2 volume :=
  (Complex.continuous_ofReal.comp (h.1.continuous_deriv (by norm_num))).memLp_of_hasCompactSupport
    (h.2.1.deriv.comp_left (g:=Complex.ofReal) rfl)

def smoothRay (φ : ℝ → ℝ) (h : Test φ) : RayL2 := (dmem φ h).toLp _
theorem smoothRay_ae (φ : ℝ → ℝ) (h : Test φ) :
    (smoothRay φ h : ℝ → ℂ) =ᵐ[volume] fun r => ((deriv φ r:ℝ):ℂ) :=
  (dmem φ h).coeFn_toLp

private def box (k : ℕ) : RayL2 :=
  indicatorConstLp 2 (s:=QuadraticGalerkinTests.window k) measurableSet_Icc (by
    change volume (Icc _ _) ≠ ⊤
    rw [Real.volume_Icc]
    exact ENNReal.ofReal_ne_top) (1:ℂ)

private theorem box_ae (k : ℕ) : (box k : ℝ → ℂ) =ᵐ[volume] (QuadraticGalerkinTests.window k).indicator (fun _ => (1:ℂ)) :=
  indicatorConstLp_coeFn

private theorem derivative_bound {φ ψ : ℝ → ℝ} {k : ℕ} {δ : ℝ}
    (hφ : Test φ) (hψ : Test ψ) (sφ : tsupport φ ⊆ QuadraticGalerkinTests.window k) (sψ : tsupport ψ ⊆ QuadraticGalerkinTests.window k)
    (hδ : 0≤δ) (h2 : ∀ x ∈ QuadraticGalerkinTests.window k, |deriv (deriv φ) x - deriv (deriv ψ) x|≤δ) :
    ∀ x ∈ QuadraticGalerkinTests.window k, |deriv φ x - deriv ψ x|≤δ*upper k := by
  let F := fun x => deriv φ x - deriv ψ x
  have dφ := (contDiff_infty_iff_deriv.mp hφ.1).2.differentiable (by simp)
  have dψ := (contDiff_infty_iff_deriv.mp hψ.1).2.differentiable (by simp)
  have vanish {g : ℝ → ℝ} (sg : tsupport g ⊆ QuadraticGalerkinTests.window k) {x : ℝ} (hx : x∉QuadraticGalerkinTests.window k) :
      deriv (deriv g) x=0 := by
    by_contra hh
    exact hx (sg (tsupport_deriv_subset (support_deriv_subset hh)))
  have F0 : F 0=0 := by
    have hh : (0:ℝ)∉QuadraticGalerkinTests.window k := fun h => (lower_pos k).not_ge h.1
    simp only [F,deriv_of_notMem_tsupport (fun h => hh (sφ h)),
      deriv_of_notMem_tsupport (fun h => hh (sψ h)),sub_zero]
  have slopes (x : ℝ) (_hx : x ∈ Icc (0:ℝ) (upper k)) : ‖deriv F x‖≤δ := by
    rw [show deriv F x = _ from ((dφ x).hasDerivAt.sub (dψ x).hasDerivAt).deriv,Real.norm_eq_abs]
    by_cases hx : x∈QuadraticGalerkinTests.window k
    · exact h2 x hx
    · simp only [vanish sφ hx,vanish sψ hx,sub_self,abs_zero,hδ]
  intro x hx
  have hx0 := (lower_pos k).le.trans hx.1
  have hx' : x∈Icc (0:ℝ) (upper k) := ⟨hx0,hx.2⟩
  have h := (convex_Icc (0:ℝ) (upper k)).norm_image_sub_le_of_norm_deriv_le
    (fun y _ => (dφ y).sub (dψ y)) slopes (left_mem_Icc.mpr (hx0.trans hx.2)) hx'
  change ‖F x-F 0‖≤δ*‖x-0‖ at h
  simpa only [F0,sub_zero,Real.norm_eq_abs,abs_of_nonneg hx0] using
    h.trans (by simpa only [sub_zero,Real.norm_eq_abs,abs_of_nonneg hx0] using mul_le_mul_of_nonneg_left hx.2 hδ)

private theorem energy_bound {φ ψ : ℝ → ℝ} {k : ℕ} {δ : ℝ}
    (hφ : Test φ) (hψ : Test ψ) (sφ : tsupport φ ⊆ QuadraticGalerkinTests.window k) (sψ : tsupport ψ ⊆ QuadraticGalerkinTests.window k)
    (hδ : 0≤δ) (h2 : ∀ x ∈ QuadraticGalerkinTests.window k, |deriv (deriv φ) x - deriv (deriv ψ) x|≤δ) :
    ‖smoothRay φ hφ-smoothRay ψ hψ‖ ≤ δ*(upper k*‖box k‖) := by
  rw [← mul_assoc]
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [Lp.coeFn_sub (smoothRay φ hφ) (smoothRay ψ hψ),
    smoothRay_ae φ hφ,smoothRay_ae ψ hψ,box_ae k] with r hd hv hw hb
  rw [hd,Pi.sub_apply,hv,hw,hb,←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
  by_cases hr : r∈QuadraticGalerkinTests.window k
  · simpa only [indicator_of_mem hr,norm_one,mul_one] using derivative_bound hφ hψ sφ sψ hδ h2 r hr
  · simp only [deriv_of_notMem_tsupport (fun h => hr (sφ h)),deriv_of_notMem_tsupport (fun h => hr (sψ h)),
      sub_self,abs_zero,indicator_of_notMem hr,norm_zero,mul_zero,le_refl]

/-- Uniform energy control for the smooth two-jet topology on a fixed
annulus, with a constant chosen before either smooth profile. -/
theorem energy_window_modulus (k : ℕ) : ∃ C : ℝ, 0≤C ∧ ∀ {φ ψ : ℝ → ℝ}
    (hφ : Test φ) (hψ : Test ψ), tsupport φ ⊆ QuadraticGalerkinTests.window k →
    tsupport ψ ⊆ QuadraticGalerkinTests.window k → ∀ {δ : ℝ}, 0≤δ →
    (∀ x ∈ QuadraticGalerkinTests.window k, |deriv (deriv φ) x-deriv (deriv ψ) x|≤δ) →
    ‖smoothRay φ hφ-smoothRay ψ hψ‖ ≤ δ*C := by
  exact ⟨upper k*‖box k‖,mul_nonneg (by unfold upper; positivity) (norm_nonneg _),
    fun hφ hψ sφ sψ _ hδ h₂ => energy_bound hφ hψ sφ sψ hδ h₂⟩

private theorem represented_ray (n : ℕ) (j : Fin n) :
    ∃ z : Fin (count n) → ℝ, model (frame n) (fun i => (z i:ℂ))=smoothRay (family j) (family_test j) := by
  classical
  obtain ⟨c,h⟩ := represented n j
  refine ⟨c,Lp.ext (Filter.EventuallyEq.trans (model_ae _ _) ?_)⟩
  filter_upwards [smoothRay_ae (family j) (family_test j)] with r hr
  rw [hr]
  have dm := HasDerivAt.fun_sum (u:=Finset.univ) (fun i _ =>
    (((frame n).smooth i).differentiable (by simp) r).hasDerivAt.const_mul (c i))
  have hd : deriv (family j) r=∑ i, c i*deriv ((frame n).test i) r := by
    rw [show family j=(fun x => ∑ i, c i*(frame n).test i x) from funext h]
    exact dm.deriv
  simp only [hd,Complex.ofReal_sum,Complex.ofReal_mul,jet]

/-- Every sufficiently large Galerkin space approximates the requested
smooth compact energy datum in the full Hilbert norm. -/
theorem eventually_approximate_test_real {φ : ℝ → ℝ} (h : Test φ) {ε : ℝ} (hε : 0<ε) :
    ∀ᶠ n in atTop, ∃ z : Fin (count n) → ℝ, ‖model (frame n) (fun i => (z i:ℂ))-smoothRay φ h‖<ε := by
  obtain ⟨k,hk,approx⟩ := dense_tests h
  let C := upper k*‖box k‖
  have hc : 0≤C := mul_nonneg (by unfold upper; positivity) (norm_nonneg _)
  let δ := ε/(C+1)
  have den : 0<C+1 := by linarith
  have hδ : 0<δ := div_pos hε den
  obtain ⟨j,hj,hjet⟩ := approx δ hδ
  have b := energy_bound h (family_test j) hk hj hδ.le (fun x hx => (hjet x hx).2)
  have small : δ*C<ε := calc
    δ*C < δ*(C+1) := mul_lt_mul_of_pos_left (by linarith) hδ
    _ = ε := div_mul_cancel₀ _ den.ne'
  filter_upwards [eventually_gt_atTop j] with n hn
  obtain ⟨z,hz⟩ := represented_ray n ⟨j,hn⟩
  exact ⟨z,by rw [hz,norm_sub_rev]; exact b.trans_lt small⟩

theorem eventually_approximate_test {φ : ℝ → ℝ} (h : Test φ) {ε : ℝ} (hε : 0<ε) :
    ∀ᶠ n in atTop, ∃ z : Fin (count n) → ℂ, ‖model (frame n) z-smoothRay φ h‖<ε := by
  filter_upwards [eventually_approximate_test_real h hε] with n hn
  obtain ⟨z,hz⟩ := hn
  exact ⟨fun i => (z i:ℂ),hz⟩

#print axioms eventually_approximate_test_real
#print axioms eventually_approximate_test
end HBL.TypeIIDynamicSelection.QuadraticGalerkinEnergyDensity
