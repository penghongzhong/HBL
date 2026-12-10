import HBL.V7.Item14CartesianScaling
import HBL.V7.Original30Interpolation
import HBL.V7.Original31Physical
import HBL.V7.Original37Taylor
import HBL.V7.Original48Bridge
import HBL.V7.Original50Assembly

namespace HBL.V7

/- The clock is the one fixed at the beginning of the renormalization.
The same physical scale is used in returning the correction to time t. -/
theorem same_physical_clock (T ν : ℝ) : Item47.clock T ν = Item14.clock T ν := rfl

theorem same_return_scale {T t ν : ℝ} (hν : 1 < ν) (ht : t < T) :
    PhysicalReturn.lam ν (Item14.clock T ν t) = Item14.scale T ν t :=
  Item47.physical_clock hν ht

theorem same_inverse_square_row (v : Item14.Field) (x : Item14.X) :
    Item30.potential (fun y => ‖v y‖^4) x = ∫ y, Item14.densityRow v x y := rfl

#print axioms same_physical_clock
#print axioms same_return_scale
#print axioms same_inverse_square_row
#print axioms Item30.potential_bound
#print axioms Item30.Input.original30_corrected
#print axioms Item30.interpolate
#print axioms Item30.hartree_row
#print axioms Item31.Frame.original31_corrected
#print axioms Item31.Frame.physical_equation
#print axioms Item37.expand
#print axioms Item37.shell_cost
#print axioms Item37.endpoint
#print axioms Item37.original37_corrected
#print axioms Item47.support_of_run
#print axioms Item47.source_order
#print axioms Item47.original47_corrected
#print axioms Item48.original48_corrected
#print axioms Item48.rotation_factor
#print axioms Item48.split_of_trichotomy
#print axioms Item49.Split.diagonal
#print axioms Item49.Model.original49_corrected
#print axioms Item49.Model.difference
#print axioms Item49.Model.toGreen
#print axioms Item50.late_construction
#print axioms Item50.assembly_to_ball
#print axioms Item50.parameters
#print axioms Item50.correction_limit
end HBL.V7

