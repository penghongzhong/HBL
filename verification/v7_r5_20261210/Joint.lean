import HBL.V7.Item14CartesianScaling
import HBL.V7.Original29Abel
import HBL.V7.Original41Spatial
import HBL.V7.Original44Action
import HBL.V7.Original47Assembly
import HBL.V7.Original50FixedPoint

/- Equality by reduction of the nonlinearities appearing on the two
sides of the physical-to-rescaled calculation. -/
theorem HBL.V7.same_hartree (v : HBL.V7.Item14.Field) :
    HBL.V7.Item41.hartree v = HBL.V7.Item14.hartree v := rfl

#print axioms HBL.V7.same_hartree
#print axioms HBL.V7.Original29.abel
#print axioms HBL.V7.Original29.original29_inversion
#print axioms HBL.V7.Original29.original29_to_36
#print axioms HBL.V7.Item33.original33_corrected
#print axioms HBL.V7.Item33.scale_derivative
#print axioms HBL.V7.Item33.enough_depth
#print axioms HBL.V7.Item41.Spatial.original41_corrected
#print axioms HBL.V7.Item41.Spatial.derivative_agrees
#print axioms HBL.V7.Item41.Factors.weighted_remainder
#print axioms HBL.V7.Item44.remote_action
#print axioms HBL.V7.Item44.channels
#print axioms HBL.V7.Item45.Far.cap
#print axioms HBL.V7.Item45.original45_gluing
#print axioms HBL.V7.Item46.pull_rates
#print axioms HBL.V7.Item46.residual
#print axioms HBL.V7.Item47.terminal_limit
#print axioms HBL.V7.Item47.assembly_handoff
#print axioms HBL.V7.Item50.weighted_fixed_point

