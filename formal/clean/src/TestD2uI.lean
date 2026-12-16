import Guess2uI
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.PackT.U2.GenI
set_option maxHeartbeats 4100000000
set_option maxRecDepth 260000

theorem testDAI : matchesU (squash (concreteAI 5 dU1)) rowDAI = true := by
  decide +kernel

end QSR.Integration.Ord.AxisField.Lower.PackT.U2.GenI
