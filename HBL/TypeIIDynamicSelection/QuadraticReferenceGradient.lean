import HBL.TypeIIDynamicSelection.QuadraticSourcePrimitive
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-! Conversion from the physical radial gradient of an approximate field
to the critical L² coordinate via the endpoint term r |A(r)|². -/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology InnerProductSpace ENNReal
namespace HBL.TypeIIDynamicSelection.QuadraticReferenceGradient
open HBL.TypeIIDynamicSelection.TerminalMassRigidity HBL.TypeIIDynamicSelection.QuadraticSourcePrimitive
private abbrev μ : Measure ℝ := volume.restrict (Ioi 0)

theorem radial_gradient_identity {e : RayL2} {A : ℝ → ℂ}
    (pos : ∀ᵐ r : ℝ, r≤0 → e r=0)
    (rep : ∀ r : ℝ, 0<r → energyPrimitive e r = (r:ℂ)*A r)
    (diff : ∀ r : ℝ, 0<r → DifferentiableAt ℝ A r)
    (finite : IntegrableOn (fun r => (r*‖deriv A r‖)^2) (Ioi 0))
    (origin : ContinuousWithinAt (fun r : ℝ => r*‖A r‖^2) (Ici 0) 0)
    (far : Tendsto (fun r : ℝ => r*‖A r‖^2) atTop (𝓝 0)) :
    ‖e‖^2 = ∫ r in Ioi (0:ℝ), (r*‖deriv A r‖)^2 := by
  let jet := fun r : ℝ => A r + r • deriv A r
  have aeJet : (fun r => e r) =ᵐ[μ] jet := by
    filter_upwards [primitive_jet e,ae_restrict_mem (μ:=volume) (measurableSet_Ioi (a:=(0:ℝ)))] with r he hr
    have jet' := ((hasDerivAt_id r).ofReal_comp.mul (diff r hr).hasDerivAt)
    have eq := he.unique (jet'.congr_of_eventuallyEq (by
      filter_upwards [Ioi_mem_nhds hr] with x hx using rep x hx))
    simpa only [jet,Complex.real_smul,Complex.ofReal_one,one_mul,id_eq] using eq
  have Eint : Integrable (fun r => ‖jet r‖^2) μ := by
    apply (((Lp.memLp e).integrable_norm_pow (by norm_num : (2:ℕ)≠0)).integrableOn (s:=Ioi 0)).congr
    filter_upwards [aeJet] with r hr using congrArg (fun z : ℂ => ‖z‖^2) hr
  have eSq : ‖e‖^2 = ∫r,‖jet r‖^2 ∂μ := by
    rw [←real_inner_self_eq_norm_sq (x:=e),L2.inner_def]
    simp only [real_inner_self_eq_norm_sq]
    calc (∫ r,‖e r‖^2) = ∫ r in Ioi (0:ℝ),‖e r‖^2 := by
           apply (setIntegral_eq_integral_of_ae_compl_eq_zero _).symm
           filter_upwards [pos] with r hr hn
           simp [hr (le_of_not_gt hn)]
         _ = _ := integral_congr_ae (aeJet.mono fun r hr => congrArg (fun z : ℂ => ‖z‖^2) hr)
  let F := fun r : ℝ => r*‖A r‖^2
  have hd (r : ℝ) (hr : 0<r) :
      HasDerivAt F (‖jet r‖^2-(r*‖deriv A r‖)^2) r := by
    apply ((hasDerivAt_id r).mul (diff r hr).hasDerivAt.norm_sq).congr_deriv
    simp only [jet,norm_add_sq_real,real_inner_smul_right,norm_smul,Real.norm_of_nonneg hr.le,id_eq,one_mul]
    ring
  have endpts := integral_Ioi_of_hasDerivAt_of_tendsto origin hd (Eint.sub finite) far
  rw [integral_sub Eint finite] at endpts
  simpa only [zero_mul,sub_zero,sub_eq_zero,←eSq] using endpts
#print axioms radial_gradient_identity
end HBL.TypeIIDynamicSelection.QuadraticReferenceGradient
