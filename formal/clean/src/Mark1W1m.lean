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
theorem mark1W1m (hw : w∈O) (hr : OrderW1m O x y z 4 r) (hs : OrderW1m O x y z 4 s) (hb : OrderW1m O x y z 2 b)
    (h : OrderW1m O x y z 6 (onceW1m x y z w r s b)) :
    OrderW1m O x y z 6 (face1W1l x y z) := by
  have hx := xmemW1m O x y z
  have hy := ymemW1m O x y z
  have hz := zmemW1m O x y z
  have rem := ((((((((hx.mul hx).mul hx).mul hr).scale (natCast_mem O.toSubring 1920)).mono (show 6≤_ by decide)).add (((((((hx.mul hx).mul hx).mul hs).scale (natCast_mem O.toSubring 1680)).scale (O.toSubring.neg_mem O.one_mem)).mono (show 6≤_ by decide)).add ((((((hx.mul hx).mul hy).mul hr).scale (natCast_mem O.toSubring 5040)).scale (O.toSubring.neg_mem O.one_mem)).mono (show 6≤_ by decide)))).add ((((((hx.mul hx).mul hy).mul hs).scale (natCast_mem O.toSubring 7096)).mono (show 6≤_ by decide)).add ((((((hx.mul hy).mul hy).mul hr).scale (natCast_mem O.toSubring 7096)).mono (show 6≤_ by decide)).add ((((((hx.mul hy).mul hy).mul hs).scale (natCast_mem O.toSubring 10587)).scale (O.toSubring.neg_mem O.one_mem)).mono (show 6≤_ by decide))))).add (((((((hx.mul hy).mul hz).scale hw).scale (natCast_mem O.toSubring 130)).mono (show 6≤_ by decide)).add (((((((hy.mul hy).mul hy).mul hr).scale (natCast_mem O.toSubring 3529)).scale (O.toSubring.neg_mem O.one_mem)).mono (show 6≤_ by decide)).add (((((hy.mul hy).mul hy).mul hs).scale (natCast_mem O.toSubring 6752)).mono (show 6≤_ by decide)))).add (((((((hy.mul hy).mul hz).scale hw).scale (natCast_mem O.toSubring 52)).scale (O.toSubring.neg_mem O.one_mem)).mono (show 6≤_ by decide)).add (((((hy.mul hz).mul hb).scale (natCast_mem O.toSubring 13)).mono (show 6≤_ by decide)).add ((((hz.mul hs).scale hw).scale (natCast_mem O.toSubring 13)).mono (show 6≤_ by decide)))))) 
  convert h.sub rem using 1
  simp only [onceW1m,face1W1l,Nat.cast_ofNat]
  ring

end QSR.Integration.Ord.AxisField.Lower
