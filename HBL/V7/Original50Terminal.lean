import HBL.V7.Original50Mass
import HBL.V7.Original50Weak
import HBL.V7.Original50Energy
import HBL.V7.Original47Clock
import Mathlib.Analysis.Complex.Trigonometric

/-! Physical-time consequences of the prescribed gradient decomposition.
The existence of an evolution with this decomposition is not assumed elsewhere
in the construction of the linear or nonlinear bounds. -/
noncomputable section
open Filter MeasureTheory Set
open scoped Topology RealInnerProductSpace
namespace HBL.V7.Item50Terminal
open Item50Energy

def grad (f : X → ℂ) (x : X) : E :=
  WithLp.toLp 2 (fun j => fderiv ℝ f x (EuclideanSpace.basisFun (Fin 3) ℝ j))

def wave (f : X → ℂ) (k θ : ℝ) (x : X) : ℂ :=
  Complex.exp ((θ : ℂ)*Complex.I) • (Real.sqrt k • f (k • x))

theorem chain (f : X → ℂ) (hf : Differentiable ℝ f) (k θ : ℝ) (x : X) :
    grad (wave f k θ) x = Complex.exp ((θ : ℂ)*Complex.I) •
      (Real.sqrt k • (k • grad f (k • x))) := by
  have h := (((hf (k • x)).hasFDerivAt.comp x
    ((hasFDerivAt_id (𝕜 := ℝ) x).const_smul k)).const_smul (Real.sqrt k)).const_smul
      (Complex.exp ((θ : ℂ)*Complex.I))
  ext i
  change fderiv ℝ (wave f k θ) x (EuclideanSpace.basisFun (Fin 3) ℝ i) =
    Complex.exp ((θ : ℂ)*Complex.I) •
      (Real.sqrt k • (k • fderiv ℝ f (k • x) (EuclideanSpace.basisFun (Fin 3) ℝ i)))
  have hd : fderiv ℝ (wave f k θ) x = _ := h.fderiv
  rw [hd]
  simp only [smul_apply,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.id_apply,map_smul]

theorem density (f : X → ℂ) (hf : Differentiable ℝ f) (k θ : ℝ) (hk : 0 < k)
    (W B : H) (hw : ∀ᵐ x : X, W x = grad f x)
    (hb : ∀ᵐ x : X, B x = grad (wave f k θ) x) :
    ∀ᵐ x : X, ‖B x‖^2 = k^3 * ‖W (k • x)‖^2 := by
  have hs : ∀ᵐ x : X, W (k • x) = grad f (k • x) := by
    apply ae_of_ae_map (f := fun x : X => k • x)
      (p := fun y => W y = grad f y) (by fun_prop)
    rw [Measure.map_addHaar_smul volume hk.ne']
    exact Measure.ae_smul_measure hw _
  filter_upwards [hs,hb] with x h e
  rw [e,chain f hf,h,norm_smul,Complex.norm_exp_ofReal_mul_I,one_mul,norm_smul,
    norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos hk,abs_of_nonneg (Real.sqrt_nonneg _),
    mul_pow,Real.sq_sqrt hk.le]
  ring

def lengthScale (T ν t : ℝ) := (T-t) ^ (1/2+ν)
def freq (T ν t : ℝ) := PhysicalReturn.lam ν (Item47.clock T ν t)

theorem scale_formula {T ν t : ℝ} (hν : 1 < ν) (ht : t < T) :
    0 < lengthScale T ν t ∧ freq T ν t = (lengthScale T ν t)⁻¹ := by
  have hp := sub_pos.mpr ht
  exact ⟨Real.rpow_pos_of_pos hp _, (Item47.physical_clock hν ht).trans (Real.rpow_neg hp.le _)⟩

theorem terminal {T ν γ : ℝ} (hT : 0 < T) (hν : 1 < ν) (f : X → ℂ)
    (hf : Differentiable ℝ f) (W : H) (hW : W ≠ 0) (hw : ∀ᵐ x : X, W x = grad f x)
    (B R : ℝ → H) (g : H)
    (hb : ∀ t ∈ Ico 0 T, ∀ᵐ x : X, B t x =
        grad (wave f (freq T ν t) (γ*Real.log (T-t))) x)
    (hr : Tendsto R (𝓝[<] T) (𝓝 g)) :
    (∀ t ∈ Ico 0 T, ‖B t + R t‖ ≤ ‖W‖ + ‖R t‖) ∧
    (∀ v : H, ¬ Tendsto (fun t => B t + R t) (𝓝[<] T) (𝓝 v)) ∧
    ∀ (φ : X → ℝ), Continuous φ → ∀ C : ℝ, (∀ x, |φ x| ≤ C) →
      Tendsto (fun t => ∫ x, φ x * ‖(B t+R t : H) x‖^2) (𝓝[<] T)
        (𝓝 (φ 0 * ‖W‖^2 + ∫ x, φ x * ‖g x‖^2)) := by
  have hi : Tendsto (fun t : ℝ => t) (𝓝[<] T) (𝓝 T) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hl : Tendsto (fun t => T-t) (𝓝[<] T) (𝓝 0) := by
    simpa only [sub_self] using (tendsto_const_nhds (x := T)).sub hi
  have ha : Tendsto (lengthScale T ν) (𝓝[<] T) (𝓝 0) :=
    hl.rpow_const_nhds_zero (by linarith : 0 < 1/2+ν)
  have htime : ∀ᶠ t in 𝓝[<] T, t ∈ Ico 0 T := by
    filter_upwards [self_mem_nhdsWithin,hi.eventually (lt_mem_nhds hT)] with t ht hp
    exact ⟨le_of_lt hp,ht⟩
  have hp : ∀ᶠ t in 𝓝[<] T, 0 < lengthScale T ν t :=
    htime.mono fun _ h => (scale_formula hν h.2).1
  have hd (t : ℝ) (ht : t ∈ Ico 0 T) : ∀ᵐ x : X, ‖B t x‖^2 =
      (lengthScale T ν t)⁻¹ ^3 * ‖W ((lengthScale T ν t)⁻¹ • x)‖^2 := by
    obtain ⟨p,e⟩ := scale_formula hν ht.2
    rw [← e]
    exact density f hf _ _ (e.symm ▸ inv_pos.mpr p) W (B t) hw (hb t ht)
  have he := htime.mono hd
  have hnorm := Item50Mass.fixed hp he
  have hweak := Item50Weak.weak (hnorm.mono fun _ h => h.le) (by
    intro φ hc hC h0
    simpa only [h0,zero_mul] using Item50Mass.mass ha hp he φ hc 1 hC)
  refine ⟨?_,no_limit hW hnorm hweak hr,fun φ hc C hC =>
    measure_limit hnorm hweak hr hc hC (Item50Mass.mass ha hp he φ hc C hC)⟩
  intro t ht
  have h := Item50Mass.weighted (scale_formula hν ht.2).1 (hd t ht) (fun _ => 1)
  simp only [one_mul,Item50Mass.square] at h
  have eq : ‖B t‖ = ‖W‖ := by nlinarith [norm_nonneg (B t),norm_nonneg W]
  exact (norm_add_le _ _).trans (by rw [eq])

#print axioms chain
#print axioms density
#print axioms scale_formula
#print axioms terminal
end HBL.V7.Item50Terminal
