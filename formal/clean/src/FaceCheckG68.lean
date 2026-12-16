import FaceDataG68
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
set_option maxHeartbeats 6000000
set_option maxRecDepth 12000
open Fast Pack

set_option maxHeartbeats 1800000000
set_option maxRecDepth 120000
theorem rowG68 :
    checkFace68 6 5 24 originalG59 faceG68 = true := by
  decide +kernel

end QSR.Integration.Ord.AxisField.Lower
