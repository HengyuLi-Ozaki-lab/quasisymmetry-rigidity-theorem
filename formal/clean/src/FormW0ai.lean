import WideA0ah
import WideB0ah
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.Fiber0ah
open QSR.Target QSR.LocalJet Third IsLocalRing Fast PackT FaceZ Triple0ac ShearGd Cone0ag
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 420000000
set_option maxRecDepth 160000
attribute [local instance] czW1f

variable {F : Type} [Field F] [CharZero F]

theorem atAW (a b l w p q r ξ T J d v C D i : F) :
    formAW (grid a b l w p q r ξ T J d v C D i)=(C*(((((-48)*D)*(a^3))*i)+(((16*(a^3))*i)*v))) := by rfl

theorem atBW (a b l w p q r ξ T J d v C D i : F) :
    formBW (grid a b l w p q r ξ T J d v C D i)=(C*(((C*((((5184*D)*(a^4))*i)+(((4992*(a^4))*i)*v)))+(D*((((D*((((((-576)*D)*(a^3))*i)-(((1728*(a^3))*i)*J))+(((768*(a^3))*i)*v)))-(((1152*(a^3))*i)*(J^2)))+(d*((((288*(a^3))*d)*i)-(((288*(a^3))*i)*J))))+(v*((((((-576)*(a^3))*d)*i)+(((768*(a^3))*i)*J))+(((2112*(a^3))*i)*v))))))+(v*((d*(((((-96)*(a^3))*d)*i)+(((96*(a^3))*i)*J)))+(v*((((192*(a^3))*d)*i)+(((2496*(a^3))*i)*v))))))) := by rfl
end QSR.Integration.Ord.AxisField.Lower.Fiber0ah
