import HBL.V7.Item14TimePullback
import HBL.V7.Item14GroundThreshold
import HBL.V7.Item14HartreeDerivative

/-! Actual physical-space PDE equivalence, and the exact perturbation
identity with the real directional derivative of the Hartree map. -/
noncomputable section
open Set Filter MeasureTheory InnerProductSpace
open scoped Topology ContDiff
namespace HBL.V7.Item14

/-- All Riesz integrals are required to be absolutely convergent at the
evaluation time. No evolution equation is assumed. -/
def AdmissibleAt (v : Flow) (s : ℝ) : Prop :=
  (∀ y : X, JointRegular v s y) ∧ ContDiff ℝ 2 (v s) ∧
    ∀ y : X, Integrable (densityRow (v s) y)

theorem integrable_scaled (l g : ℝ) (hl : 0 < l) (v : Field) (x : X)
    (hi : Integrable (densityRow v (l • x))) :
    Integrable (densityRow (scaled l g v) x) := by
  refine ((hi.comp_smul hl.ne').const_mul (l^4)).congr ?_
  exact Filter.Eventually.of_forall (fun y => (density_scaled l g hl v x y).symm)

/-- Pullback of the solution predicate on the exact corresponding time image.
This uses actual derivatives and volume integrals, not an assumed PDE. -/
theorem time_interval_iff (T ν γ : ℝ) (v : Flow) (hν : 1 < ν)
    (hv : ∀ t ∈ Ico 0 T, AdmissibleAt v (clock T ν t)) :
    (∀ t ∈ Ico 0 T, ∀ x : X, Integrable (densityRow (lift T ν γ v t) x)) ∧
    ((∀ t ∈ Ico 0 T, ∀ x : X, physicalResidual (lift T ν γ v) t x = 0) ↔
      (∀ s ∈ clock T ν '' Ico 0 T, ∀ y : X, normalizedResidual ν γ v s y = 0)) := by
  refine ⟨?_, ?_⟩
  · intro t ht x
    exact integrable_scaled _ _ (clock_jets T ν γ t hν ht.2).1 _ x ((hv t ht).2.2 _)
  constructor
  · intro h s hs
    obtain ⟨t,ht,rfl⟩ := hs
    exact (physical_iff_normalized T ν γ t v hν ht.2 (hv t ht).1 (hv t ht).2.1).mp (h t ht)
  · intro h t ht
    exact (physical_iff_normalized T ν γ t v hν ht.2 (hv t ht).1 (hv t ht).2.1).mpr
      (h _ ⟨t,ht,rfl⟩)

def perturb (q : Flow) : Flow := fun s => ground + q s

def linearized (w : Field) (x : X) : ℂ :=
  deriv (fun a : ℝ => hartree (fun y => ground y + (a : ℂ) * w y) x) 0

def remainder (w : Field) (x : X) : ℂ :=
  hartree (ground + w) x - hartree ground x - linearized w x

def threshold (ν γ : ℝ) (f : Field) (x : X) : ℂ :=
  Complex.I * (beta ν : ℂ) * dil f x + (omega ν γ : ℂ) * f x

def perturbationResidual (ν γ : ℝ) (q : Flow) (s : ℝ) (x : X) : ℂ :=
  Complex.I * deriv (fun t => q t x) s + Laplacian.laplacian (q s) x +
    linearized (q s) x + (s : ℂ)⁻¹ * threshold ν γ ground x +
    (s : ℂ)⁻¹ * threshold ν γ (q s) x + remainder (q s) x

theorem perturbation_identity (ν γ : ℝ) (q : Flow) (s : ℝ) (x : X)
    (hq2 : ContDiff ℝ 2 (q s))
    (hqt : DifferentiableAt ℝ (fun t => q t x) s)
    (hstationary : Laplacian.laplacian ground x + hartree ground x = 0) :
    normalizedResidual ν γ (perturb q) s x = perturbationResidual ν γ q s x := by
  have htime : deriv (fun t => perturb q t x) s = deriv (fun t => q t x) s := by
    exact (hqt.hasDerivAt.const_add (ground x)).deriv
  have hlap : Laplacian.laplacian (perturb q s) x =
      Laplacian.laplacian ground x + Laplacian.laplacian (q s) x :=
    ground_smooth.contDiffAt.laplacian_add hq2.contDiffAt
  have hdil : dil (perturb q s) x = dil ground x + dil (q s) x := by
    have hw := ground_smooth.differentiable (by norm_num) x
    have hq := hq2.differentiable (by norm_num) x
    unfold dil perturb
    rw [(hw.hasFDerivAt.add hq.hasFDerivAt).fderiv]
    simp only [Pi.add_apply,add_apply]
    ring
  unfold normalizedResidual physicalResidual
  rw [htime,hlap,hdil]
  unfold perturbationResidual remainder threshold perturb
  simp only [Pi.add_apply,Complex.ofReal_div]
  rw [show Laplacian.laplacian ground x = -hartree ground x from
    eq_neg_of_add_eq_zero_left hstationary]
  simp only [div_eq_mul_inv]
  ring

theorem actual_linearization (q : Flow) (s : ℝ) (x : X)
    (hq2 : ContDiff ℝ 2 (q s)) (hi : Integrable (densityRow (q s) x))
    (hw : Integrable (densityRow ground x)) :
    Integrable (densityRow (perturb q s) x) ∧
    HasDerivAt (fun a : ℝ => hartree (fun y => ground y + (a : ℂ) * q s y) x)
      (linearized (q s) x) 0 := by
  constructor
  · have h := densityRow_direction_integrable ground (q s) x
      ground_smooth.continuous hq2.continuous hw hi 1
    simpa only [Complex.ofReal_one,one_mul,perturb,Pi.add_def] using h
  · exact (hartree_direction_differentiableAt ground (q s) x
      ground_smooth.continuous hq2.continuous hw hi).hasDerivAt

#print axioms time_interval_iff
#print axioms perturbation_identity
#print axioms actual_linearization
end HBL.V7.Item14
