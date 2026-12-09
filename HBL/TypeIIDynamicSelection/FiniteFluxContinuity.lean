import HBL.TypeIIDynamicSelection.FiniteMassBalance
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Joint continuity of the *corrected* mass current. Its real multiplication
potential cancels in the current, so no smoothness at the origin is required. -/
noncomputable section
open Set MeasureTheory Filter
open scoped Topology
namespace HBL.TypeIIDynamicSelection.FiniteFluxContinuity
open FiniteMassBalance DynamicMassRadius
variable {ι : Type*} [Fintype ι]

theorem field_and_flux_continuous {φ : ι → ℝ → ℝ} {X D : ℝ → ι → ℂ}
    (hφ : ∀ i, ContDiff ℝ (⊤ : ℕ∞) (φ i))
    (hX : Continuous X) (hD : Continuous D) (V : ℝ → ℝ → ℝ) :
    let F := synthesis φ X
    let e := fun t r => projectionResidual φ X D t r - Complex.I*(V t r:ℂ)*F t r
    Continuous (fun p : ℝ × ℝ => F p.1 p.2) ∧ Continuous (fun p : ℝ × ℝ => effectiveFlux F e p.1 p.2) := by
  let F := synthesis φ X
  let E := projectionResidual φ X D
  let e := fun t r => E t r - Complex.I*(V t r:ℂ)*F t r
  have joint {ψ : ι → ℝ → ℝ} {Y : ℝ → ι → ℂ} (hψ : ∀ i, Continuous (ψ i)) (hY : Continuous Y) :
      Continuous (fun p : ℝ × ℝ => synthesis ψ Y p.1 p.2) := by
    unfold synthesis
    apply continuous_finsetSum
    intro i _
    exact (((continuous_apply i).comp hY).comp continuous_fst).mul
      (Complex.continuous_ofReal.comp ((hψ i).comp continuous_snd))
  have cf := joint (fun i => (hφ i).continuous) hX
  have cd := joint (fun i => (hφ i).continuous) hD
  have c₁ := joint (fun i => (hφ i).continuous_deriv (by simp)) hX
  have c₂ := joint (fun i => (contDiff_infty_iff_deriv.mp (hφ i)).2.continuous_deriv (by simp)) hX
  have ce : Continuous (fun p : ℝ × ℝ => E p.1 p.2) := cd.sub (continuous_const.mul c₂)
  have der (t r : ℝ) : deriv (F t) r=synthesis (fun i => deriv (φ i)) X t r := by
    apply HasDerivAt.deriv
    unfold F synthesis
    apply HasDerivAt.fun_sum
    intro i _
    exact ((((hφ i).differentiable (by simp) r).hasDerivAt).ofReal_comp).const_mul _
  have cJ : Continuous (fun p : ℝ × ℝ => current F p.1 p.2) := by
    unfold current
    simp_rw [der]
    exact Complex.continuous_im.comp (cf.star.mul c₁)
  have cin : Continuous (fun p : ℝ × ℝ => ∫ r in (0:ℝ)..p.2, (star (F p.1 r)* E p.1 r).re) :=
    intervalIntegral.continuous_parametric_primitive_of_continuous
      (f:=fun t r => (star (F t r)*E t r).re) (Complex.continuous_re.comp (cf.star.mul ce))
  refine ⟨cf,?_⟩
  change Continuous (fun p : ℝ × ℝ => effectiveFlux F e p.1 p.2)
  have eq (t r : ℝ) : effectiveFlux F e t r=effectiveFlux F E t r :=
    effectiveFlux_of_realPotential F E V t r
  simp_rw [eq]
  exact (cJ.sub (cJ.comp (continuous_fst.prodMk continuous_const))).sub cin

#print axioms field_and_flux_continuous
end HBL.TypeIIDynamicSelection.FiniteFluxContinuity
