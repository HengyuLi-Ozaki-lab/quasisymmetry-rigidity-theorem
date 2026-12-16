import Shape0w
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.Fast0w
open QSR.Target QSR.LocalJet Third IsLocalRing Fast PackT FaceZ

set_option maxRecDepth 400000
set_option maxHeartbeats 1800000000

theorem testFull :
    SmallAB.test 1 4 4 ((runCode codeFull).plus (((PackT.Data.atom 2).mul dual).neg)) = true :=
  by decide +kernel

end QSR.Integration.Ord.AxisField.Lower.Fast0w
