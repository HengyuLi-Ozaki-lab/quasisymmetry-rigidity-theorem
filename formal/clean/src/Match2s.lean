import Tables2s

noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.PackT
set_option maxRecDepth 190000
set_option maxHeartbeats 480000000

theorem matchH2s : FaceZ.shiftedH 2 = h2s := by
  apply matchesU_spec
  decide +kernel

theorem matchF2s : runCode rhs2o = f2s := by
  apply matchesU_spec
  decide +kernel

end QSR.Integration.Ord.AxisField.Lower.PackT
