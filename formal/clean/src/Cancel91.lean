import Form91
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 6500000
set_option maxRecDepth 12000

set_option maxHeartbeats 60000000
set_option maxRecDepth 50000

theorem cancel91P0 {F : Type} [Field F] [CharZero F] (xY ν xa xw : F) :
    form91P0 1 (cd90 xY ν) (cf90 xY ν) (ν-2*xY) (cq90 xY ν) 0 xa xw xY = 0 := by
  unfold form91P0 cd90 cf90 cq90
  ring

theorem cancel91P1 {F : Type} [Field F] [CharZero F] (xY ν xa xw : F) :
    form91P1 1 (cd90 xY ν) (cf90 xY ν) (cz90 xY ν) (ν-2*xY) (cq90 xY ν) (cr90 xY ν) 0 xa xw xY = 0 := by
  unfold form91P1 cd90 cf90 cz90 cq90 cr90
  ring

theorem cancel91P2 {F : Type} [Field F] [CharZero F] (xY ν xa xw : F) :
    form91P2 1 (cd90 xY ν) (cf90 xY ν) (cz90 xY ν) (cM90 xY ν) (ν-2*xY) (cq90 xY ν) (cr90 xY ν) (cN90 xY ν) 0 xa xw xY = 0 := by
  unfold form91P2 cd90 cf90 cz90 cM90 cq90 cr90 cN90
  ring

theorem cancel91P3 {F : Type} [Field F] [CharZero F] (xY ν xa xw : F) :
    form91P3 1 (cd90 xY ν) (cf90 xY ν) (cz90 xY ν) (cM90 xY ν) (cL90 xY ν) (ν-2*xY) (cq90 xY ν) (cr90 xY ν) (cN90 xY ν) (cT90 xY ν) 0 xa xw xY = 0 := by
  unfold form91P3 cd90 cf90 cz90 cM90 cL90 cq90 cr90 cN90 cT90
  ring

theorem cancel91P4 {F : Type} [Field F] [CharZero F] (xY ν xa xw : F) :
    form91P4 1 (cd90 xY ν) (cf90 xY ν) (cz90 xY ν) (cM90 xY ν) (cL90 xY ν) (cU90 xY ν) (ν-2*xY) (cq90 xY ν) (cr90 xY ν) (cN90 xY ν) (cT90 xY ν) (cV90 xY ν) 0 xa xw xY = 0 := by
  unfold form91P4 cd90 cf90 cz90 cM90 cL90 cU90 cq90 cr90 cN90 cT90 cV90
  ring

end QSR.Integration.Ord.AxisField.Lower
