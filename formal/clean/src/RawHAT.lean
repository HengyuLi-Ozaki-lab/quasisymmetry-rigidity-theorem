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

noncomputable def lowH {F : Type} [CommRing F] (a b lam w t r5 r6 r7 r8 x p f j y v g i r9 r10 r11 r12 r13 r14 r15 r16 : F) : F :=
    ((((((-((1040*(a^5))*(b*(t*(x^2)))))+
    (((48*(a^5))*(b*(t*p)))+
    (-((3*(a^4))*((b^2)*((lam^2)*(t^3)))))))+
    (((-((72*((a^4)*b))*((lam*w)*((t^2)*x))))+
    (-((18*((a^4)*b))*(lam*((t^3)*r6)))))+
    ((-((6*(a^4))*(b*(lam*(t^3)))))+
    (-((18*(a^4))*(b*((t^3)*r5)))))))+
    (((-((144*((a^4)*b))*((t^2)*(r7*x))))+
    (((120*(a^4))*((lam^2)*(t*(x^2))))+
    (-((36*(a^4))*((lam^2)*(t*p))))))+
    (((-((4488*(a^4))*((w^2)*(t*(x^2)))))+
    ((168*(a^4))*((w^2)*(t*p))))+
    (((288*((a^4)*w))*((t^2)*(r6*x)))+
    (-((120*(a^4))*(w*((t^2)*x))))))))+
    (((((144*(a^4))*((t^3)*r6))+
    (((192*(a^4))*((t^3)*r9))+
    (-((72*(a^4))*((t^3)*r12)))))+
    (((-(72*((a^4)*(t^3))))+
    ((4096*(a^4))*((x^2)*y)))+
    ((-((968*(a^4))*(x*v)))+
    (-((656*(a^4))*(p*y))))))+
    ((((164*((a^4)*g))+
    ((18*((a^3)*(b^2)))*(lam*((t^3)*r8))))+
    ((-((3*((a^3)*b))*((lam^2)*((w^2)*(t^3)))))+
    (-((18*((a^3)*b))*((lam^2)*((t^2)*y))))))+
    ((((18*((a^3)*b))*((lam*w)*((t^3)*r7)))+
    (-((144*((a^3)*b))*((w*(t^2))*(r8*x)))))+
    (((12*((a^3)*b))*((t^3)*(r6*r8)))+
    (-((30*(a^3))*(b*((t^3)*(r7^2))))))))))+
    (((((-((48*(a^3))*(b*((t^3)*r8))))+
    ((-((48*(a^3))*(b*((t^3)*r11))))+
    ((24*(a^3))*(b*((t^3)*r14)))))+
    (((-((128*(a^3))*(b*(t*(y^2)))))+
    (-((66*(a^3))*(lam*((w^2)*(t^3))))))+
    ((-((192*((a^3)*lam))*((w*t)*(x*y))))+
    ((96*((a^3)*lam))*(w*(t*v))))))+
    (((-((120*(a^3))*(lam*((t^2)*y))))+
    (((6*(a^3))*((w^2)*((t^3)*r5)))+
    (-((360*((a^3)*(w^2)))*((t^2)*(r7*x))))))+
    (((-((36*((a^3)*w))*((t^3)*(r6*r7))))+
    (-((108*(a^3))*(w*((t^3)*r7)))))+
    ((-((216*(a^3))*(w*((t^3)*r10))))+
    ((72*(a^3))*(w*((t^3)*r13)))))))+
    (((((24*(a^3))*((t^2)*(r5*y)))+
    (((72*((a^3)*t))*(r7*(x*y)))+
    ((72*(a^3))*(t*(r7*v)))))+
    ((((72*((a^2)*b))*((w*(t^3))*(r7*r8)))+
    (-((72*((a^2)*b))*(w*((t^3)*r15)))))+
    ((-((30*((a^2)*(lam^2)))*((w^2)*((t^2)*y))))+
    ((30*(a^2))*((lam^2)*(t*(y^2)))))))+
    (((((48*((a^2)*(w^2)))*((t^3)*(r6*r8)))+
    ((6*(a^2))*((w^2)*((t^3)*(r7^2)))))+
    (((96*(a^2))*((w^2)*((t^3)*r8)))+
    ((192*(a^2))*((w^2)*((t^3)*r11)))))+
    (((-((48*(a^2))*((w^2)*((t^3)*r14))))+
    (-((402*(a^2))*((w^2)*(t*(y^2))))))+
    ((192*((a^2)*(y^3)))+
    (-((36*(a*b))*((w^2)*((t^3)*(r8^2)))))))))))

noncomputable def rawH : Term55 :=
    (.add (.add (.add (.add (.add (.neg (.mul (.mul (.lit 1040) (.pow (.atom 2) 5)) (.mul (.atom 3) (.mul (.pow (.atom 0) 2) (.pow xCode2g 2)))))
    (.add (.mul (.mul (.lit 48) (.pow (.atom 2) 5)) (.mul (.atom 3) (.mul (.pow (.atom 0) 2) xCode2g.der)))
    (.neg (.mul (.mul (.lit 3) (.pow (.atom 2) 4)) (.mul (.pow (.atom 3) 2) (.mul (.pow (.atom 4) 2) (.pow (.pow (.atom 0) 2) 3)))))))
    (.add (.add (.neg (.mul (.mul (.lit 72) (.mul (.pow (.atom 2) 4) (.atom 3))) (.mul (.mul (.atom 4) W74) (.mul (.pow (.pow (.atom 0) 2) 2) xCode2g))))
    (.neg (.mul (.mul (.lit 18) (.mul (.pow (.atom 2) 4) (.atom 3))) (.mul (.atom 4) (.mul (.pow (.pow (.atom 0) 2) 3) (.atom 6))))))
    (.add (.neg (.mul (.mul (.lit 6) (.pow (.atom 2) 4)) (.mul (.atom 3) (.mul (.atom 4) (.pow (.pow (.atom 0) 2) 3)))))
    (.neg (.mul (.mul (.lit 18) (.pow (.atom 2) 4)) (.mul (.atom 3) (.mul (.pow (.pow (.atom 0) 2) 3) (.atom 5))))))))
    (.add (.add (.neg (.mul (.mul (.lit 144) (.mul (.pow (.atom 2) 4) (.atom 3))) (.mul (.pow (.pow (.atom 0) 2) 2) (.mul (.atom 7) xCode2g))))
    (.add (.mul (.mul (.lit 120) (.pow (.atom 2) 4)) (.mul (.pow (.atom 4) 2) (.mul (.pow (.atom 0) 2) (.pow xCode2g 2))))
    (.neg (.mul (.mul (.lit 36) (.pow (.atom 2) 4)) (.mul (.pow (.atom 4) 2) (.mul (.pow (.atom 0) 2) xCode2g.der))))))
    (.add (.add (.neg (.mul (.mul (.lit 4488) (.pow (.atom 2) 4)) (.mul (.pow W74 2) (.mul (.pow (.atom 0) 2) (.pow xCode2g 2)))))
    (.mul (.mul (.lit 168) (.pow (.atom 2) 4)) (.mul (.pow W74 2) (.mul (.pow (.atom 0) 2) xCode2g.der))))
    (.add (.mul (.mul (.lit 288) (.mul (.pow (.atom 2) 4) W74)) (.mul (.pow (.pow (.atom 0) 2) 2) (.mul (.atom 6) xCode2g)))
    (.neg (.mul (.mul (.lit 120) (.pow (.atom 2) 4)) (.mul W74 (.mul (.pow (.pow (.atom 0) 2) 2) xCode2g))))))))
    (.add (.add (.add (.mul (.mul (.lit 144) (.pow (.atom 2) 4)) (.mul (.pow (.pow (.atom 0) 2) 3) (.atom 6)))
    (.add (.mul (.mul (.lit 192) (.pow (.atom 2) 4)) (.mul (.pow (.pow (.atom 0) 2) 3) (.atom 9)))
    (.neg (.mul (.mul (.lit 72) (.pow (.atom 2) 4)) (.mul (.pow (.pow (.atom 0) 2) 3) (.atom 12))))))
    (.add (.add (.neg (.mul (.lit 72) (.mul (.pow (.atom 2) 4) (.pow (.pow (.atom 0) 2) 3))))
    (.mul (.mul (.lit 4096) (.pow (.atom 2) 4)) (.mul (.pow xCode2g 2) yCode2g)))
    (.add (.neg (.mul (.mul (.lit 968) (.pow (.atom 2) 4)) (.mul xCode2g yCode2g.der)))
    (.neg (.mul (.mul (.lit 656) (.pow (.atom 2) 4)) (.mul xCode2g.der yCode2g))))))
    (.add (.add (.add (.mul (.lit 164) (.mul (.pow (.atom 2) 4) yCode2g.der.der))
    (.mul (.mul (.lit 18) (.mul (.pow (.atom 2) 3) (.pow (.atom 3) 2))) (.mul (.atom 4) (.mul (.pow (.pow (.atom 0) 2) 3) (.atom 8)))))
    (.add (.neg (.mul (.mul (.lit 3) (.mul (.pow (.atom 2) 3) (.atom 3))) (.mul (.pow (.atom 4) 2) (.mul (.pow W74 2) (.pow (.pow (.atom 0) 2) 3)))))
    (.neg (.mul (.mul (.lit 18) (.mul (.pow (.atom 2) 3) (.atom 3))) (.mul (.pow (.atom 4) 2) (.mul (.pow (.pow (.atom 0) 2) 2) yCode2g))))))
    (.add (.add (.mul (.mul (.lit 18) (.mul (.pow (.atom 2) 3) (.atom 3))) (.mul (.mul (.atom 4) W74) (.mul (.pow (.pow (.atom 0) 2) 3) (.atom 7))))
    (.neg (.mul (.mul (.lit 144) (.mul (.pow (.atom 2) 3) (.atom 3))) (.mul (.mul W74 (.pow (.pow (.atom 0) 2) 2)) (.mul (.atom 8) xCode2g)))))
    (.add (.mul (.mul (.lit 12) (.mul (.pow (.atom 2) 3) (.atom 3))) (.mul (.pow (.pow (.atom 0) 2) 3) (.mul (.atom 6) (.atom 8))))
    (.neg (.mul (.mul (.lit 30) (.pow (.atom 2) 3)) (.mul (.atom 3) (.mul (.pow (.pow (.atom 0) 2) 3) (.pow (.atom 7) 2))))))))))
    (.add (.add (.add (.add (.neg (.mul (.mul (.lit 48) (.pow (.atom 2) 3)) (.mul (.atom 3) (.mul (.pow (.pow (.atom 0) 2) 3) (.atom 8)))))
    (.add (.neg (.mul (.mul (.lit 48) (.pow (.atom 2) 3)) (.mul (.atom 3) (.mul (.pow (.pow (.atom 0) 2) 3) (.atom 11)))))
    (.mul (.mul (.lit 24) (.pow (.atom 2) 3)) (.mul (.atom 3) (.mul (.pow (.pow (.atom 0) 2) 3) (.atom 14))))))
    (.add (.add (.neg (.mul (.mul (.lit 128) (.pow (.atom 2) 3)) (.mul (.atom 3) (.mul (.pow (.atom 0) 2) (.pow yCode2g 2)))))
    (.neg (.mul (.mul (.lit 66) (.pow (.atom 2) 3)) (.mul (.atom 4) (.mul (.pow W74 2) (.pow (.pow (.atom 0) 2) 3))))))
    (.add (.neg (.mul (.mul (.lit 192) (.mul (.pow (.atom 2) 3) (.atom 4))) (.mul (.mul W74 (.pow (.atom 0) 2)) (.mul xCode2g yCode2g))))
    (.mul (.mul (.lit 96) (.mul (.pow (.atom 2) 3) (.atom 4))) (.mul W74 (.mul (.pow (.atom 0) 2) yCode2g.der))))))
    (.add (.add (.neg (.mul (.mul (.lit 120) (.pow (.atom 2) 3)) (.mul (.atom 4) (.mul (.pow (.pow (.atom 0) 2) 2) yCode2g))))
    (.add (.mul (.mul (.lit 6) (.pow (.atom 2) 3)) (.mul (.pow W74 2) (.mul (.pow (.pow (.atom 0) 2) 3) (.atom 5))))
    (.neg (.mul (.mul (.lit 360) (.mul (.pow (.atom 2) 3) (.pow W74 2))) (.mul (.pow (.pow (.atom 0) 2) 2) (.mul (.atom 7) xCode2g))))))
    (.add (.add (.neg (.mul (.mul (.lit 36) (.mul (.pow (.atom 2) 3) W74)) (.mul (.pow (.pow (.atom 0) 2) 3) (.mul (.atom 6) (.atom 7)))))
    (.neg (.mul (.mul (.lit 108) (.pow (.atom 2) 3)) (.mul W74 (.mul (.pow (.pow (.atom 0) 2) 3) (.atom 7))))))
    (.add (.neg (.mul (.mul (.lit 216) (.pow (.atom 2) 3)) (.mul W74 (.mul (.pow (.pow (.atom 0) 2) 3) (.atom 10)))))
    (.mul (.mul (.lit 72) (.pow (.atom 2) 3)) (.mul W74 (.mul (.pow (.pow (.atom 0) 2) 3) (.atom 13))))))))
    (.add (.add (.add (.mul (.mul (.lit 24) (.pow (.atom 2) 3)) (.mul (.pow (.pow (.atom 0) 2) 2) (.mul (.atom 5) yCode2g)))
    (.add (.mul (.mul (.lit 72) (.mul (.pow (.atom 2) 3) (.pow (.atom 0) 2))) (.mul (.atom 7) (.mul xCode2g yCode2g)))
    (.mul (.mul (.lit 72) (.pow (.atom 2) 3)) (.mul (.pow (.atom 0) 2) (.mul (.atom 7) yCode2g.der)))))
    (.add (.add (.mul (.mul (.lit 72) (.mul (.pow (.atom 2) 2) (.atom 3))) (.mul (.mul W74 (.pow (.pow (.atom 0) 2) 3)) (.mul (.atom 7) (.atom 8))))
    (.neg (.mul (.mul (.lit 72) (.mul (.pow (.atom 2) 2) (.atom 3))) (.mul W74 (.mul (.pow (.pow (.atom 0) 2) 3) (.atom 15))))))
    (.add (.neg (.mul (.mul (.lit 30) (.mul (.pow (.atom 2) 2) (.pow (.atom 4) 2))) (.mul (.pow W74 2) (.mul (.pow (.pow (.atom 0) 2) 2) yCode2g))))
    (.mul (.mul (.lit 30) (.pow (.atom 2) 2)) (.mul (.pow (.atom 4) 2) (.mul (.pow (.atom 0) 2) (.pow yCode2g 2)))))))
    (.add (.add (.add (.mul (.mul (.lit 48) (.mul (.pow (.atom 2) 2) (.pow W74 2))) (.mul (.pow (.pow (.atom 0) 2) 3) (.mul (.atom 6) (.atom 8))))
    (.mul (.mul (.lit 6) (.pow (.atom 2) 2)) (.mul (.pow W74 2) (.mul (.pow (.pow (.atom 0) 2) 3) (.pow (.atom 7) 2)))))
    (.add (.mul (.mul (.lit 96) (.pow (.atom 2) 2)) (.mul (.pow W74 2) (.mul (.pow (.pow (.atom 0) 2) 3) (.atom 8))))
    (.mul (.mul (.lit 192) (.pow (.atom 2) 2)) (.mul (.pow W74 2) (.mul (.pow (.pow (.atom 0) 2) 3) (.atom 11))))))
    (.add (.add (.neg (.mul (.mul (.lit 48) (.pow (.atom 2) 2)) (.mul (.pow W74 2) (.mul (.pow (.pow (.atom 0) 2) 3) (.atom 14)))))
    (.neg (.mul (.mul (.lit 402) (.pow (.atom 2) 2)) (.mul (.pow W74 2) (.mul (.pow (.atom 0) 2) (.pow yCode2g 2))))))
    (.add (.mul (.lit 192) (.mul (.pow (.atom 2) 2) (.pow yCode2g 3)))
    (.neg (.mul (.mul (.lit 36) (.mul (.atom 2) (.atom 3))) (.mul (.pow W74 2) (.mul (.pow (.pow (.atom 0) 2) 3) (.pow (.atom 8) 2)))))))))))

noncomputable def remH : Term55 :=
    .sub (.mul (.pow (.atom 0) 2) remH2l) rawH

end QSR.Integration.Ord.AxisField.Lower.FourthAT
