import HBL.AffineTailOperators
import HBL.V7.Original23Op
import HBL.V7.Original44Endpoint
import HBL.V7.Original48Bridge
import HBL.V7.Original50Normalized

namespace HBL.V7

theorem same_dyadic_kernel (x y : ℝ) :
    Item23.hartreeKernel x y = HBL.Modulation.AffineTail.hartreeKernel x y := rfl

theorem same_endpoint_weight (q n : ℕ) (ν : ℝ) (m : ℕ) :
    Item44.shift (2*ν*q+n) m = ν*q + ((n + 2*m + 3 : ℕ):ℝ)/2 :=
  Item42.endpoint_weight q n ν m

theorem endpoint_off_grid (q n : ℕ) :
    Item44.shift (1/2) 0 ≠ 2*(q:ℝ) + n/2 := by
  simpa [Item44.shift] using Item42.outside_lattice q n

#print axioms same_dyadic_kernel
#print axioms same_endpoint_weight
#print axioms endpoint_off_grid
#print axioms Item23.scaled_kernel
#print axioms Item23.coeff_formula
#print axioms Item23.operator
#print axioms Item23.original23_corrected
#print axioms Item42.kernel_row
#print axioms Item42.projection
#print axioms Item42.Diagonal.estimate
#print axioms Item42.original42_corrected
#print axioms Item42.principal
#print axioms Item44.endpoint_frequency
#print axioms Item44.endpoint_lower
#print axioms Item44.Slot.wave_action
#print axioms Item44.Slot.invert
#print axioms Item44.System.original44_corrected
#print axioms Item44.seven_physical
#print axioms Item44.time_clock
#print axioms Item44.System.transfer
#print axioms Item46.Jet.rate
#print axioms Item46.Hessian.decay
#print axioms Item46.original46_corrected
#print axioms Item46.threshold
#print axioms Item47.original47_corrected
#print axioms Item48.split_of_trichotomy
#print axioms Item49.Model.original49_corrected
#print axioms Item50.order_iff
#print axioms Item50.many_orders
#print axioms Item50.at_order
#print axioms Item50.normalized_at_order
end HBL.V7
