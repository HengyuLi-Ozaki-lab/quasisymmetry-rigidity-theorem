import Form92
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 6500000
set_option maxRecDepth 12000

set_option maxHeartbeats 250000000
set_option maxRecDepth 50000

theorem cancel92H0 {F : Type} [Field F] [CharZero F] (xY ν xa xw xZ xR : F) :
    form92H0 1 (cd90 xY ν) (cf90 xY ν) (cz90 xY ν) (ν-2*xY) (cq90 xY ν) (cr90 xY ν) 0 xa xw xY xZ xR = 0 := by
  unfold form92H0 cd90 cf90 cz90 cq90 cr90
  ring

theorem cancel92H1 {F : Type} [Field F] [CharZero F] (xY ν xa xw xZ xR : F) :
    form92H1 1 (cd90 xY ν) (cf90 xY ν) (cz90 xY ν) (cM90 xY ν) (ν-2*xY) (cq90 xY ν) (cr90 xY ν) (cN90 xY ν) 0 xa xw xY xZ xR = 0 := by
  unfold form92H1 cd90 cf90 cz90 cM90 cq90 cr90 cN90
  ring

theorem cancel92H2 {F : Type} [Field F] [CharZero F] (xY ν xa xw xZ xR : F) :
    form92H2 1 (cd90 xY ν) (cf90 xY ν) (cz90 xY ν) (cM90 xY ν) (cL90 xY ν) (ν-2*xY) (cq90 xY ν) (cr90 xY ν) (cN90 xY ν) (cT90 xY ν) 0 xa xw xY xZ xR = 0 := by
  unfold form92H2 cd90 cf90 cz90 cM90 cL90 cq90 cr90 cN90 cT90
  ring

theorem cancel92H3 {F : Type} [Field F] [CharZero F] (xY ν xa xw xZ xR : F) :
    form92H3 1 (cd90 xY ν) (cf90 xY ν) (cz90 xY ν) (cM90 xY ν) (cL90 xY ν) (cU90 xY ν) (ν-2*xY) (cq90 xY ν) (cr90 xY ν) (cN90 xY ν) (cT90 xY ν) (cV90 xY ν) 0 xa xw xY xZ xR = 0 := by
  unfold form92H3 cd90 cf90 cz90 cM90 cL90 cU90 cq90 cr90 cN90 cT90 cV90
  ring

end QSR.Integration.Ord.AxisField.Lower
