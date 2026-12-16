import FormsGW0m
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 3800000000
set_option maxRecDepth 300000
attribute [local instance] czW1f

theorem homogeneousDeepW0m {L : Type} [Field L] (a w x d f g v p q r e : L) :
    e^6*gDeepW0m a w x d f g v p q r=
      gDeepW0m a (e*w) (e*x) (e^2*d) (e^3*f) (e^4*g) (e*v) (e^2*p) (e^3*q) (e^4*r) := by
  unfold gDeepW0m
  ring

theorem homogeneousLeftW0m {L : Type} [Field L] (a l w x d f g v p q r e : L) :
    e^5*gLeftW0m a l w x d f g v p q r=
      gLeftW0m a l (e*w) (e*x) (e^2*d) (e^3*f) (e^4*g) (e*v) (e^2*p) (e^3*q) (e^4*r) := by
  unfold gLeftW0m
  ring

theorem homogeneousRightW0m {L : Type} [Field L] (a w x d f g v p q r e : L) :
    e^5*gRightW0m a w x d f g v p q r=
      gRightW0m a (e*w) (e*x) (e^2*d) (e^3*f) (e^4*g) (e*v) (e^2*p) (e^3*q) (e^4*r) := by
  unfold gRightW0m
  ring

theorem homogeneousCoreW0m {L : Type} [Field L] (a c l w p6 p8 x d f v p q e : L) :
    e^4*gCoreW0m a c l w p6 p8 x d f v p q=
      gCoreW0m a c l (e*w) p6 p8 (e*x) (e^2*d) (e^3*f) (e*v) (e^2*p) (e^3*q) := by
  unfold gCoreW0m
  ring


end QSR.Integration.Ord.AxisField.Lower
