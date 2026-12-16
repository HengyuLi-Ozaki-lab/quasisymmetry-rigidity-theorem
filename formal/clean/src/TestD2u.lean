import Guess2u
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.PackT.U2
set_option maxHeartbeats 1800000000
set_option maxRecDepth 260000

theorem testD : matchesU (squash (concrete 5 dU1)) rowD = true := by
  decide +kernel

end QSR.Integration.Ord.AxisField.Lower.PackT.U2
