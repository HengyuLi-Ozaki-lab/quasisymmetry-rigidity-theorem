import Guess2u
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.PackT.U2
set_option maxHeartbeats 1800000000
set_option maxRecDepth 260000

theorem testH : matchesU (squash (concrete 5 h2s)) rowH = true := by
  decide +kernel

end QSR.Integration.Ord.AxisField.Lower.PackT.U2
