import Glue23Gr
import SevenGq
noncomputable section
namespace QSR.Integration.LiveSx.StepGp.UpperGr
open QSR.Target QSR.LocalJet Ord.AxisField.Lower.PackT
set_option maxHeartbeats 1100000000
set_option maxRecDepth 240000

-- All seven frames have exactly one possible degree above the error cutoff.
theorem e30 : Rings.topTest zcurl30=true := by decide +kernel
theorem e32 : Rings.topTest zcurl32=true := by decide +kernel
theorem e40 : Rings.topTest zcurl40=true := by decide +kernel
theorem e42 : Rings.topTest zcurl42=true := by decide +kernel
theorem e43 : Rings.topTest zcurl43=true := by decide +kernel
theorem e52 : Rings.topTest zcurl52=true := by decide +kernel
theorem e54 : Rings.topTest zcurl54=true := by decide +kernel

theorem terminal : zeroCheck (Rings.balance zcurl30.base zcurl32.base
    zcurl40.base zcurl42.base zcurl43.tilt zcurl52.base zcurl54.base)=true :=
  by decide +kernel

theorem exclude (h : Job) (y : Initial h) : False :=
  Rings.no_balance h.b
    (Rings.Hold.head (okcurl30 y) e30).1
    (Rings.Hold.head (okcurl32 y) e32).1
    (Rings.Hold.head (okcurl40 y) e40).1
    (Rings.Hold.head (okcurl42 y) e42).1
    (Rings.Hold.head (okcurl43 y) e43).2
    (Rings.Hold.head (okcurl52 y) e52).1
    (Rings.Hold.head (okcurl54 y) e54).1
    terminal

end QSR.Integration.LiveSx.StepGp.UpperGr
