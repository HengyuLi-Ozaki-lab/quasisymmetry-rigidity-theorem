import Data74
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 6500000
set_option maxRecDepth 12000

noncomputable def symV76 : Term55 := .mul (.pow (.atom 0) 2) s73
noncomputable def pp76 {F : Type} [Field F] (a x d f v p q : F) : F :=
  4*p^2-8*p*v*x+4*q*v+16*a^2*(d^2-2*d*x^2+f*x)
noncomputable def sympp76 : Term55 :=
  (.add (.add (.sub (.mul (.lit 4) (.pow (.der symV76) 2)) (.mul (.mul (.mul (.lit 8) (.der symV76)) symV76) X74)) (.mul (.mul (.lit 4) (.der (.der symV76))) symV76)) (.mul (.mul (.lit 16) (.pow (.atom 2) 2)) (.add (.sub (.pow (.der X74) 2) (.mul (.mul (.lit 2) (.der X74)) (.pow X74 2))) (.mul (.der (.der X74)) X74))))

noncomputable def ps76 {F : Type} [Field F] (a w j x d f v p : F) : F :=
  4*j*a^2*d+w*(10*p*v+2*v^2*x+72*a^2*d*x-16*a^2*f+8*a^2*x^3)
noncomputable def symps76 : Term55 :=
  (.add (.mul (.mul (.mul (.lit 4) (.pow (.atom 0) 2)) (.pow (.atom 2) 2)) (.der X74)) (.mul W74 (.add (.sub (.add (.add (.mul (.mul (.lit 10) (.der symV76)) symV76) (.mul (.mul (.lit 2) (.pow symV76 2)) X74)) (.mul (.mul (.mul (.lit 72) (.pow (.atom 2) 2)) (.der X74)) X74)) (.mul (.mul (.lit 16) (.pow (.atom 2) 2)) (.der (.der X74)))) (.mul (.mul (.lit 8) (.pow (.atom 2) 2)) (.pow X74 3)))))

noncomputable def hh76 {F : Type} [Field F] (a x d f g v p q r : F) : F :=
  8*a^2*(-2*p*d*x+p*f-q*d-2*q*x^2-r*x+2*v*d^2+2*v*f*x+v*g)
noncomputable def symhh76 : Term55 :=
  (.mul (.mul (.lit 8) (.pow (.atom 2) 2)) (.add (.add (.add (.sub (.sub (.sub (.add (.mul (.mul (.mul (.neg (.lit 2) ) (.der symV76)) (.der X74)) X74) (.mul (.der symV76) (.der (.der X74)))) (.mul (.der (.der symV76)) (.der X74))) (.mul (.mul (.lit 2) (.der (.der symV76))) (.pow X74 2))) (.mul (.der (.der (.der symV76))) X74)) (.mul (.mul (.lit 2) symV76) (.pow (.der X74) 2))) (.mul (.mul (.mul (.lit 2) symV76) (.der (.der X74))) X74)) (.mul symV76 (.der (.der (.der X74))))))

noncomputable def hs76 {F : Type} [Field F] (a w j x d f v p q r : F) : F :=
  j*a^2*(4*p*x-2*q+8*v*d+16*v*x^2)+w*(13*p*v^2+16*p*a^2*d+28*p*a^2*x^2+52*q*a^2*x+8*r*a^2+24*v*a^2*d*x-36*v*a^2*f)
noncomputable def symhs76 : Term55 :=
  (.add (.mul (.mul (.pow (.atom 0) 2) (.pow (.atom 2) 2)) (.add (.add (.sub (.mul (.mul (.lit 4) (.der symV76)) X74) (.mul (.lit 2) (.der (.der symV76)))) (.mul (.mul (.lit 8) symV76) (.der X74))) (.mul (.mul (.lit 16) symV76) (.pow X74 2)))) (.mul W74 (.sub (.add (.add (.add (.add (.add (.mul (.mul (.lit 13) (.der symV76)) (.pow symV76 2)) (.mul (.mul (.mul (.lit 16) (.der symV76)) (.pow (.atom 2) 2)) (.der X74))) (.mul (.mul (.mul (.lit 28) (.der symV76)) (.pow (.atom 2) 2)) (.pow X74 2))) (.mul (.mul (.mul (.lit 52) (.der (.der symV76))) (.pow (.atom 2) 2)) X74)) (.mul (.mul (.lit 8) (.der (.der (.der symV76)))) (.pow (.atom 2) 2))) (.mul (.mul (.mul (.mul (.lit 24) symV76) (.pow (.atom 2) 2)) (.der X74)) X74)) (.mul (.mul (.mul (.lit 36) symV76) (.pow (.atom 2) 2)) (.der (.der X74))))))


noncomputable def leftP76 : Term55 :=
  .mul (.mul (.lit 2) (.pow (.atom 2) 3)) originalP59
noncomputable def remP76 : Term55 := .sub leftP76 (.add sympp76 symps76)
noncomputable def remH76 : Term55 := .sub HP74 (.add symhh76 symhs76)

end QSR.Integration.Ord.AxisField.Lower
