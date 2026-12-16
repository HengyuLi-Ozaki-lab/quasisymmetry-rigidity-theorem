import DataP2n
import DataH2n
import DataX2n
import DataP2n
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 1800000000
set_option maxRecDepth 200000
attribute [local instance] czW1f

theorem matchX2n {F : Type} [Field F] [CharZero F] (p A t w d j v L R Z : F) (np : p+2≠0) :
    traceX2l p t w A j (centerX2n p A t w d j) (centerY2n p A t w d j) (centerB2n p A t w d j) (A*t-w^2-v) ((numP2n p A t w d j v L R Z)/(8*(p+2))) ((numH2n p A t w d j v L R Z)/(8*(p+2))) (((rateP2n p A t w d j v L R Z)-p*(numP2n p A t w d j v L R Z))/(8*(p+2))) = ((numX2n p A t w d j v L R Z)/(8*(p+2))) := by
  unfold traceX2l numP2n numH2n numX2n rateP2n centerX2n centerY2n centerB2n
  field_simp [np]
  ring

end QSR.Integration.Ord.AxisField.Lower
