import Guess2u
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.PackT.U2
set_option maxHeartbeats 1800000000
set_option maxRecDepth 260000

theorem testR : matchesU (squash (concrete 4 dU0)) rowR = true := by
  decide +kernel

end QSR.Integration.Ord.AxisField.Lower.PackT.U2
