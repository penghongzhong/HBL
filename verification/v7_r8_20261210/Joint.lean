import HBL.V7.Original08Weyl
import HBL.V7.Original24Local
import HBL.V7.Original26Bridge
import HBL.V7.Original28Assembly
import HBL.V7.Original50Continuous
import HBL.V7.Original50Path
import HBL.V7.Original50Bubble
import HBL.V7.ComplexKernelPointwise
import HBL.V7.CutoffMultipole

namespace HBL.V7

theorem same_hartree_test : Item24.Test ComplexKernel.hartreeComplexOperator :=
  ⟨fun f g => ComplexKernel.hartree_test_integrable f g,
    fun f g => ComplexKernel.hartree_complex_weak_apply f g⟩

theorem same_outer (u v : ℝ → ℝ) (r s : ℝ) :
    u r * Item23.hartreeKernel r s * v s = CutoffMultipole.cutoffKernel u v r s := rfl

theorem same_physical_kernel (x y : Item26.X) :
    Item26.K x y = (HBL.Modulation.Monopole.physicalHartreeKernel (y-x) : ℂ) := by
  unfold Item26.K HBL.Modulation.Monopole.physicalHartreeKernel
  rw [norm_sub_rev,inv_pow]

theorem same_ground (x : Item26.X) :
    Item50Bubble.ground x = (HBL.Modulation.bubble ‖x‖ : ℂ) := rfl

/-- Real ground state, physical time, all prescribed powers and log phases.
This gives the implications of a gradient decomposition, not PDE existence. -/
theorem physical_endpoints {T ν : ℝ} (γ : ℝ) (hT : 0 < T) (hν : 1 < ν) :
    Item50Terminal.Endpoints (fun x => (HBL.Modulation.bubble ‖x‖ : ℂ)) T ν γ :=
  Item50Terminal.consequences γ hT hν Item50Bubble.profile.1 Item50Bubble.profile.2

#print axioms same_ground
#print axioms physical_endpoints
#print axioms Item50Terminal.consequences
#print axioms Item50Terminal.terminal
#print axioms Item50Bubble.profile
#print axioms Item50Mass.mass
#print axioms Item50Weak.weak
#print axioms Item50Energy.measure_limit
#print axioms Item50Energy.no_limit
#print axioms same_hartree_test
#print axioms same_outer
#print axioms same_physical_kernel
#print axioms Item08.original08_corrected
#print axioms Item08.physical
#print axioms Item08.perturb
#print axioms Item08.free
#print axioms Item24.original24_corrected
#print axioms Item24.annular
#print axioms Item24.full_operator
#print axioms Item24.anti
#print axioms Item24.full_bound
#print axioms Item26.original26_corrected
#print axioms Item26.expansion
#print axioms Item26.frobenius_source
#print axioms Item28.original28_corrected
#print axioms Item28.assemble
#print axioms Item50.ct_coupling
#print axioms Item50.continuous_at_order

end HBL.V7
