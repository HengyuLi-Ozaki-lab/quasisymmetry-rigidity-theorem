import DataP2n
import DataH2n
import DataG2n
import DataX2n
import DataO2n
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 1800000000
set_option maxRecDepth 200000
attribute [local instance] czW1f

theorem matchO2n {F : Type} [Field F] [CharZero F] (p A t w d j v L R Z : F) (np : p+2≠0) :
    traceO2l p ((numP2n p A t w d j v L R Z)/(8*(p+2))) ((numH2n p A t w d j v L R Z)/(8*(p+2))) ((numG2n p A t w d j v L R Z)/(8*(p+2))) ((numX2n p A t w d j v L R Z)/(8*(p+2))) = ((numO2n p A t w d j v L R Z)/(8*(p+2))) := by
  unfold traceO2l numP2n numH2n numG2n numX2n numO2n
  simp only [div_eq_mul_inv,mul_inv]
  ring

end QSR.Integration.Ord.AxisField.Lower
