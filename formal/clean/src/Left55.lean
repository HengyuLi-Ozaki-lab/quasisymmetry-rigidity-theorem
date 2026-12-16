import LeftUpper55
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast QSR.Projection QSR.Projection.Gauged

attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 2300000
set_option maxRecDepth 9000
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable (h : Ready u m) (r : Remaining)

open Left
theorem projection_code (h : Ready u m) (r : Remaining) :
    projectionH h r = read55 h r left55 := by
  exact Matches.value (times (over (times (times (nBase3 h r) (power (input h r 2) 2)) (power (input h r 0) 2)) (nBase8 h r)) (minus (minus (row3_0 h r) (times (over (input h r 1) (input h r 2)) (rate (row3_2 h r)))) (times (minus (plus (over (minus (plus (minus (times (times (times (nBase4 h r) (power (input h r 1) 2)) (input h r 2)) (power (input h r 0) 4)) (times (nBase2 h r) (input h r 2))) (times (times (nBase3 h r) (input h r 3)) (power (input h r 0) 4))) (times (power (input h r 0) 2) (input h r 4))) (times (times (nBase2 h r) (input h r 2)) (power (input h r 0) 2))) (over (times (times (nBase7 h r) (rate (input h r 1))) (power (input h r 0) 2)) (times (nBase6 h r) (input h r 2)))) (over (times (times (input h r 1) (input h r 0)) (rate (input h r 0))) (times (nBase3 h r) (input h r 2)))) (rate (rate (row2_0 h r))))))

end QSR.Integration.Ord.AxisField.Lower
