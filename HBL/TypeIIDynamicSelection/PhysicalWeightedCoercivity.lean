import HBL.TypeIIDynamicSelection.ConformalRadialPairing
import HBL.TypeIIDynamicSelection.ConformalPhysicalCoercivity

/-! A physical radial coercivity inequality under three explicit radial
orthogonality conditions on the real and imaginary parts. -/
noncomputable section
open MeasureTheory
namespace HBL.TypeIIDynamicSelection.PhysicalWeightedCoercivity
open ConformalRadialPairing QuadraticStaticHessian
private abbrev μ := RadialHartreePotentialEnergy.rayMeasure

theorem physical_weighted_coercivity {f g : ℝ → ℝ}
    (fc : ContDiff ℝ 1 f) (gc : ContDiff ℝ 1 g)
    (fs : HasCompactSupport f) (gs : HasCompactSupport g)
    (fW : weightedPair f W = 0) (fZ : weightedPair f Z = 0) (gW : weightedPair g W = 0) :
    let H := MovingHartreeWork.halfBackground (fun r => (W r : ℂ))
      (fun r => (⟨f r,g r⟩ : ℂ)) (fun r => (⟨f r,g r⟩ : ℂ))
    Integrable H (μ.prod μ) ∧
      kinetic f/8 + 5*kinetic g/8 ≤ kinetic f + kinetic g - ∫ p, H p ∂μ.prod μ :=
  ConformalPhysicalCoercivity.physical_ground_state_coercivity fc gc fs gs
    (by rw [(physical_mode_constraints f).1,fW,mul_zero])
    (by rw [(physical_mode_constraints f).2,fZ,mul_zero])
    (by rw [(physical_mode_constraints g).1,gW,mul_zero])

#print axioms physical_weighted_coercivity
end HBL.TypeIIDynamicSelection.PhysicalWeightedCoercivity
