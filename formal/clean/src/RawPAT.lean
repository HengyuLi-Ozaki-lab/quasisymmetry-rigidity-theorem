import Witness166
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.FourthAT
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 2400000000
set_option maxRecDepth 190000
attribute [local instance] czW1f

variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {η : K}

noncomputable def lowP {F : Type} [CommRing F] (a b lam w t r5 r6 r7 r8 x p f j y v g i r9 r10 r11 r12 r13 r14 r15 r16 : F) : F :=
    ((((120*((a^4)*(x^2)))+
    (-(8*((a^4)*p))))+
    ((-((2*(a^3))*(b*((lam^2)*(t^2)))))+
    ((-((20*(a^3))*(b*(t*y))))+
    ((12*(a^3))*(lam*(t^2))))))+
    (((-((4*(a^3))*((t^2)*r5)))+
    (-((24*(a^3))*(t*(r7*x)))))+
    ((-((2*(a^2))*((lam^2)*(t*y))))+
    ((-((40*(a^2))*((w^2)*(t*y))))+
    (6*((a^2)*(y^2)))))))

noncomputable def rawP : Term55 :=
    (.add (.add (.add (.mul (.lit 120) (.mul (.pow (.atom 2) 4) (.pow xCode2g 2)))
    (.neg (.mul (.lit 8) (.mul (.pow (.atom 2) 4) xCode2g.der))))
    (.add (.neg (.mul (.mul (.lit 2) (.pow (.atom 2) 3)) (.mul (.atom 3) (.mul (.pow (.atom 4) 2) (.pow (.pow (.atom 0) 2) 2)))))
    (.add (.neg (.mul (.mul (.lit 20) (.pow (.atom 2) 3)) (.mul (.atom 3) (.mul (.pow (.atom 0) 2) yCode2g))))
    (.mul (.mul (.lit 12) (.pow (.atom 2) 3)) (.mul (.atom 4) (.pow (.pow (.atom 0) 2) 2))))))
    (.add (.add (.neg (.mul (.mul (.lit 4) (.pow (.atom 2) 3)) (.mul (.pow (.pow (.atom 0) 2) 2) (.atom 5))))
    (.neg (.mul (.mul (.lit 24) (.pow (.atom 2) 3)) (.mul (.pow (.atom 0) 2) (.mul (.atom 7) xCode2g)))))
    (.add (.neg (.mul (.mul (.lit 2) (.pow (.atom 2) 2)) (.mul (.pow (.atom 4) 2) (.mul (.pow (.atom 0) 2) yCode2g))))
    (.add (.neg (.mul (.mul (.lit 40) (.pow (.atom 2) 2)) (.mul (.pow W74 2) (.mul (.pow (.atom 0) 2) yCode2g))))
    (.mul (.lit 6) (.mul (.pow (.atom 2) 2) (.pow yCode2g 2)))))))

noncomputable def remP : Term55 :=
    .sub (.mul (.pow (.atom 0) 2) remP2l) rawP

end QSR.Integration.Ord.AxisField.Lower.FourthAT
