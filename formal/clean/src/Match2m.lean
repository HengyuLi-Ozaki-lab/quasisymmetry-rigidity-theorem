import Data2m
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 900000000
set_option maxRecDepth 200000
attribute [local instance] czW1f

theorem matchX2m {F : Type} [Field F] [CharZero F] (A t w d j v L R : F) :
    traceX2l 0 t w A j (-d-t+5*w) (8*A+d/2+t/8-5*w/2) (16*A+4*d+3*t/2-20*w) (A*t-w^2-v)
      (fixedP2m A t w d j v L R) (fixedH2m A t w d j v L R) (rateP2m A t w d j v L R) = (fixedX2m A t w d j v L R) := by
  unfold traceX2l fixedP2m fixedH2m fixedX2m rateP2m
  ring

theorem matchO2m {F : Type} [Field F] [CharZero F] (A t w d j v L R : F) :
    traceO2l 0
      (fixedP2m A t w d j v L R) (fixedH2m A t w d j v L R) (fixedG2m A t w d j v L R) (fixedX2m A t w d j v L R) = (fixedO2m A t w d j v L R) := by
  unfold traceO2l fixedP2m fixedH2m fixedG2m fixedX2m fixedO2m
  ring

theorem matchS2m {F : Type} [Field F] [CharZero F] (A t w d j v L R : F) :
    traceR2l 0 t w A j (-d-t+5*w) (8*A+d/2+t/8-5*w/2) (16*A+4*d+3*t/2-20*w) (A*t-w^2-v)
      (fixedP2m A t w d j v L R) (fixedX2m A t w d j v L R) (rateO2m A t w d j v L R) = (fixedS2m A t w d j v L R) := by
  unfold traceR2l fixedP2m fixedX2m fixedS2m rateO2m
  ring

theorem matchT2m {F : Type} [Field F] [CharZero F] (A t w d j v L R : F) :
    traceS2l 0 t w A j (-d-t+5*w) (8*A+d/2+t/8-5*w/2) (16*A+4*d+3*t/2-20*w) (A*t-w^2-v)
      (fixedP2m A t w d j v L R) (fixedX2m A t w d j v L R) (rateS2m A t w d j v L R) = (fixedT2m A t w d j v L R) := by
  unfold traceS2l fixedP2m fixedX2m fixedT2m rateS2m
  ring

theorem matchF2m {F : Type} [Field F] [CharZero F] (A t w d j v L R : F)
    (z : 8*(2*(0:F)^3+15*0^2+12*0+4)*(fixedO2m A t w d j v L R)+(9*0^2+70*0+32)*(fixedS2m A t w d j v L R)+(0+8)*(fixedT2m A t w d j v L R)=0) :
    d^2-(2*j+5*w)*d+12*j*w+12*w^2+2*L=0 := by
  unfold fixedO2m fixedS2m fixedT2m at z
  linear_combination z/1536

end QSR.Integration.Ord.AxisField.Lower
