import DataP2n
import DataX2n
import DataT2n
import DataS2n
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 1800000000
set_option maxRecDepth 200000
attribute [local instance] czW1f

theorem matchT2n {F : Type} [Field F] [CharZero F] (p A t w d j v L R Z : F) (np : p+2≠0) :
    traceS2l p t w A j (centerX2n p A t w d j) (centerY2n p A t w d j) (centerB2n p A t w d j) (A*t-w^2-v) ((numP2n p A t w d j v L R Z)/(8*(p+2))) ((numX2n p A t w d j v L R Z)/(8*(p+2))) (((rateS2n p A t w d j v L R Z)-p*(numS2n p A t w d j v L R Z))/(8*(p+2))) = ((numT2n p A t w d j v L R Z)/(8*(p+2))) := by
  unfold traceS2l numP2n numX2n numT2n numS2n rateS2n centerX2n centerY2n centerB2n
  simp only [div_eq_mul_inv,mul_inv]
  linear_combination (norm := (unfold traceS2l centerX2n centerY2n centerB2n; ring)) -(traceS2l p t w A j (centerX2n p A t w d j) (centerY2n p A t w d j) (centerB2n p A t w d j) (A*t-w^2-v) 0 0 0)*(mul_inv_cancel₀ np)

end QSR.Integration.Ord.AxisField.Lower
