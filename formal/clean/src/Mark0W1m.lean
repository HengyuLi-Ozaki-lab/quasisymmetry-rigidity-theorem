import DiffMarkW1m
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 1600000000
set_option maxRecDepth 250000
attribute [local instance] czW1f
variable {O : ValuationSubring K} {x y z w r s b u v j η : K}
theorem mark0W1m (hw : w∈O) 
    (h : OrderW1m O x y z 5 (markW1m x y z w)) :
    OrderW1m O x y z 5 (face0W1l x y z) := by
  have hx := xmemW1m O x y z
  have hy := ymemW1m O x y z
  have hz := zmemW1m O x y z
  have rem := ((((hy.mul hz).scale hw).scale (natCast_mem O.toSubring 13)).mono (show 5≤_ by decide)) 
  convert h.sub rem using 1
  simp only [markW1m,face0W1l,Nat.cast_ofNat]
  ring

end QSR.Integration.Ord.AxisField.Lower
