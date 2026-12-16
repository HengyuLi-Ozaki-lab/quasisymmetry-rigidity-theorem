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

noncomputable def lowG {F : Type} [CommRing F] (a b lam w t r5 r6 r7 r8 x p f j y v g i r9 r10 r11 r12 r13 r14 r15 r16 : F) : F :=
    ((((((((-((256*(a^6))*((b^2)*((t^2)*(x^2)))))+
    (13056*((a^6)*(x^4))))+
    ((-((12704*(a^6))*((x^2)*p)))+
    ((-((3232*(a^6))*(x*f)))+
    (1152*((a^6)*(p^2))))))+
    (((288*((a^6)*j))+
    (((18*(a^5))*((b^3)*((lam^2)*(t^4))))+
    (-((96*((a^5)*(b^2)))*((lam*w)*((t^3)*x))))))+
    ((-((60*((a^5)*(b^2)))*(lam*((t^4)*r6))))+
    (((96*(a^5))*((b^2)*(lam*(t^4))))+
    ((144*(a^5))*((b^2)*((t^4)*r5)))))))+
    (((((960*((a^5)*(b^2)))*((t^3)*(r7*x)))+
    ((176*((a^5)*b))*((lam^2)*((t^2)*(x^2)))))+
    (((168*((a^5)*b))*((lam^2)*((t^2)*p)))+
    ((-((256*((a^5)*b))*((w^2)*((t^2)*(x^2)))))+
    ((1728*((a^5)*b))*((w*(t^3))*(r6*x))))))+
    (((-((4992*((a^5)*b))*(w*((t^3)*x))))+
    ((-((192*(a^5))*(b*((t^4)*(r6^2)))))+
    ((384*(a^5))*(b*((t^4)*r6)))))+
    ((-((576*(a^5))*(b*((t^4)*r9))))+
    (((144*(a^5))*(b*((t^4)*r12)))+
    (-((816*(a^5))*(b*(t^4)))))))))+
    ((((((22624*((a^5)*b))*(t*((x^2)*y)))+
    (-((2272*((a^5)*b))*(t*(x*v)))))+
    ((-((976*((a^5)*b))*(t*(p*y))))+
    (((64*(a^5))*(b*(t*g)))+
    (-((18432*((a^5)*lam))*(w*(t*(x^3))))))))+
    ((((6944*((a^5)*lam))*((w*t)*(x*p)))+
    (((336*((a^5)*lam))*(w*(t*f)))+
    ((672*((a^5)*lam))*((t^2)*(r6*(x^2))))))+
    ((-((192*((a^5)*lam))*((t^2)*(r6*p))))+
    ((-((288*(a^5))*(lam*((t^2)*(x^2)))))+
    ((288*(a^5))*(lam*((t^2)*p)))))))+
    ((((-((2064*(a^5))*(t*(r7*(x^3)))))+
    ((3696*((a^5)*t))*(r7*(x*p))))+
    ((-((288*(a^5))*(t*(r7*f))))+
    ((-((36*((a^4)*(b^3)))*(lam*((t^4)*r8))))+
    ((42*((a^4)*(b^2)))*((lam^2)*((w^2)*(t^4)))))))+
    (((-((36*((a^4)*(b^2)))*((lam^2)*((t^3)*y))))+
    (((12*((a^4)*(b^2)))*((lam*w)*((t^4)*r7)))+
    (-((1536*((a^4)*(b^2)))*((w*(t^3))*(r8*x))))))+
    (((456*((a^4)*(b^2)))*((t^4)*(r6*r8)))+
    (((108*(a^4))*((b^2)*((t^4)*(r7^2))))+
    (-((528*(a^4))*((b^2)*((t^4)*r8))))))))))+
    (((((((288*(a^4))*((b^2)*((t^4)*r11)))+
    (-((144*(a^4))*((b^2)*((t^4)*r14)))))+
    ((-((64*(a^4))*((b^2)*((t^2)*(y^2)))))+
    ((-((96*((a^4)*b))*((lam*(w^3))*((t^3)*x))))+
    (-((48*((a^4)*b))*((lam*(w^2))*((t^4)*r6)))))))+
    (((-((24*((a^4)*b))*(lam*((w^2)*(t^4)))))+
    ((((496*(a^4))*(b*lam))*((w*(t^2))*(x*y)))+
    (-((40*((a^4)*b))*((lam*w)*((t^2)*v))))))+
    ((-((240*((a^4)*b))*((lam*(t^3))*(r6*y))))+
    (((504*((a^4)*b))*(lam*((t^3)*y)))+
    (-((384*((a^4)*b))*((lam*(t^2))*(r8*(x^2)))))))))+
    (((((96*((a^4)*b))*((lam*(t^2))*(r8*p)))+
    (-((144*((a^4)*b))*((w^2)*((t^4)*r5)))))+
    ((-((384*((a^4)*b))*(((w^2)*(t^3))*(r7*x))))+
    (((1032*((a^4)*b))*((w*(t^4))*(r6*r7)))+
    (-((672*((a^4)*b))*(w*((t^4)*r7)))))))+
    ((((1296*((a^4)*b))*(w*((t^4)*r10)))+
    ((-((432*((a^4)*b))*(w*((t^4)*r13))))+
    (-((120*((a^4)*b))*((t^3)*(r5*y))))))+
    ((-((336*((a^4)*b))*(((t^2)*r7)*(x*y))))+
    ((-((216*((a^4)*b))*((t^2)*(r7*v))))+
    (-((96*((a^4)*(lam^2)))*((w^2)*((t^2)*(x^2))))))))))+
    ((((((112*((a^4)*(lam^2)))*((w^2)*((t^2)*p)))+
    ((120*((a^4)*(lam^2)))*((w*(t^3))*(r6*x))))+
    ((-((240*((a^4)*(lam^2)))*(w*((t^3)*x))))+
    ((-((1104*((a^4)*(lam^2)))*(t*((x^2)*y))))+
    ((752*((a^4)*(lam^2)))*(t*(x*v))))))+
    ((((72*((a^4)*(lam^2)))*(t*(p*y)))+
    ((-((48*(a^4))*((lam^2)*(t*g))))+
    (-((72*((a^4)*lam))*((w*(t^3))*(r5*x))))))+
    ((-((672*((a^4)*lam))*((w*(t^2))*(r7*(x^2)))))+
    (((144*((a^4)*lam))*((w*(t^2))*(r7*p)))+
    ((384*((a^4)*(w^3)))*((t^3)*(r6*x)))))))+
    ((((-((672*(a^4))*((w^3)*((t^3)*x))))+
    ((528*(a^4))*((w^2)*((t^4)*(r6^2)))))+
    ((-((336*(a^4))*((w^2)*((t^4)*r6))))+
    (((1152*(a^4))*((w^2)*((t^4)*r9)))+
    (-((432*(a^4))*((w^2)*((t^4)*r12)))))))+
    ((((240*(a^4))*((w^2)*(t^4)))+
    (((84832*((a^4)*(w^2)))*(t*((x^2)*y)))+
    (-((12448*((a^4)*(w^2)))*(t*(x*v))))))+
    ((-((6144*((a^4)*(w^2)))*(t*(p*y))))+
    (((848*(a^4))*((w^2)*(t*g)))+
    ((48*((a^4)*w))*((t^3)*(x*r16))))))))))+
    ((((((((896*((a^4)*w))*(((t^2)*r6)*(x*y)))+
    (-((680*((a^4)*w))*((t^2)*(r6*v)))))+
    ((-((3232*((a^4)*w))*((t^2)*(x*y))))+
    (((1992*(a^4))*(w*((t^2)*v)))+
    ((480*(a^4))*((t^3)*((r6^2)*y))))))+
    (((-((912*(a^4))*((t^3)*(r6*y))))+
    (((768*(a^4))*((t^3)*(y*r9)))+
    (-((288*(a^4))*((t^3)*(y*r12))))))+
    (((1056*(a^4))*((t^3)*y))+
    ((-((49992*(a^4))*((x^2)*(y^2))))+
    ((16784*(a^4))*(x*(y*v)))))))+
    (((((3840*(a^4))*(p*(y^2)))+
    (-((1128*(a^4))*(y*g))))+
    ((-(504*((a^4)*(v^2))))+
    ((-((144*(a^3))*((b^3)*((t^4)*(r8^2)))))+
    (-((96*((a^3)*(b^2)))*((lam*(w^2))*((t^4)*r8)))))))+
    ((((240*((a^3)*(b^2)))*((lam*(t^3))*(r8*y)))+
    ((-((912*((a^3)*(b^2)))*((w*(t^4))*(r7*r8))))+
    ((432*((a^3)*(b^2)))*(w*((t^4)*r15)))))+
    (((24*((a^3)*b))*((lam^2)*((w^4)*(t^4))))+
    (((12*((a^3)*b))*(((lam^2)*(w^2))*((t^3)*y)))+
    (-(((72*(a^3))*(b*(lam^2)))*((w*(t^3))*(r8*x)))))))))+
    ((((((42*((a^3)*b))*((lam^2)*((t^2)*(y^2))))+
    (-((96*((a^3)*b))*((lam*(w^3))*((t^4)*r7)))))+
    ((((348*(a^3))*(b*lam))*((w*(t^3))*(r7*y)))+
    ((-((192*((a^3)*b))*(((w^3)*(t^3))*(r8*x))))+
    (-((768*((a^3)*b))*(((w^2)*(t^4))*(r6*r8)))))))+
    (((-((612*((a^3)*b))*((w^2)*((t^4)*(r7^2)))))+
    ((-((240*((a^3)*b))*((w^2)*((t^4)*r8))))+
    (-((1440*((a^3)*b))*((w^2)*((t^4)*r11))))))+
    (((432*((a^3)*b))*((w^2)*((t^4)*r14)))+
    ((-((64*((a^3)*b))*((w^2)*((t^2)*(y^2)))))+
    (-(((736*(a^3))*(b*w))*(((t^2)*r8)*(x*y))))))))+
    (((((424*((a^3)*b))*((w*(t^2))*(r8*v)))+
    (-((480*((a^3)*b))*(((t^3)*r6)*(r8*y)))))+
    ((-((120*((a^3)*b))*((t^3)*((r7^2)*y))))+
    (((624*((a^3)*b))*((t^3)*(r8*y)))+
    (-((192*((a^3)*b))*((t^3)*(y*r11)))))))+
    ((((96*((a^3)*b))*((t^3)*(y*r14)))+
    (((1188*(a^3))*(b*(t*(y^3))))+
    (-((48*((a^3)*(lam^3)))*((w^3)*((t^3)*x))))))+
    (((72*((a^3)*(lam^3)))*((w*(t^2))*(x*y)))+
    (((12*((a^3)*(lam^3)))*(w*((t^2)*v)))+
    (-((132*((a^3)*(lam^2)))*(((w^2)*(t^3))*(r7*x))))))))))+
    ((((((-((96*((a^3)*lam))*((w^4)*((t^4)*r6))))+
    ((96*(a^3))*(lam*((w^4)*(t^4)))))+
    ((-((1152*((a^3)*lam))*(((w^3)*(t^2))*(x*y))))+
    (((336*((a^3)*lam))*((w^3)*((t^2)*v)))+
    (-((96*((a^3)*lam))*(((w^2)*(t^3))*(r6*y)))))))+
    (((-((24*((a^3)*lam))*((w^2)*((t^3)*y))))+
    (((4416*((a^3)*lam))*((w*t)*(x*(y^2))))+
    (-((1000*((a^3)*lam))*((w*t)*(y*v))))))+
    (((456*((a^3)*lam))*((t^2)*(r6*(y^2))))+
    ((-((1260*(a^3))*(lam*((t^2)*(y^2)))))+
    (-((408*((a^3)*(w^3)))*((t^4)*(r6*r7))))))))+
    (((((48*(a^3))*((w^3)*((t^4)*r7)))+
    (-((432*(a^3))*((w^3)*((t^4)*r10)))))+
    (((144*(a^3))*((w^3)*((t^4)*r13)))+
    (((24*((a^3)*(w^2)))*((t^3)*(r5*y)))+
    (-((2016*((a^3)*(w^2)))*(((t^2)*r7)*(x*y)))))))+
    ((((588*((a^3)*(w^2)))*((t^2)*(r7*v)))+
    ((-((1032*((a^3)*w))*(((t^3)*r6)*(r7*y))))+
    ((936*((a^3)*w))*((t^3)*(r7*y)))))+
    ((-((864*((a^3)*w))*((t^3)*(y*r10))))+
    (((288*((a^3)*w))*((t^3)*(y*r13)))+
    ((180*(a^3))*((t^2)*(r5*(y^2)))))))))+
    ((((((996*((a^3)*t))*(r7*(x*(y^2))))+
    ((36*((a^3)*t))*(r7*(y*v))))+
    (((360*((a^2)*(b^2)))*((w^2)*((t^4)*(r8^2))))+
    (((144*((a^2)*(b^2)))*((t^3)*((r8^2)*y)))+
    ((48*((a^2)*b))*((lam*(w^4))*((t^4)*r8))))))+
    (((((48*(a^2))*(b*lam))*(((w^2)*(t^3))*(r8*y)))+
    ((-((240*((a^2)*b))*((lam*(t^2))*(r8*(y^2)))))+
    ((312*((a^2)*b))*(((w^3)*(t^4))*(r7*r8)))))+
    ((-((144*((a^2)*b))*((w^3)*((t^4)*r15))))+
    ((((768*(a^2))*(b*w))*(((t^3)*r7)*(r8*y)))+
    (-((288*((a^2)*b))*((w*(t^3))*(y*r15))))))))+
    (((((72*((a^2)*(lam^2)))*((w^2)*((t^2)*(y^2))))+
    (((114*(a^2))*((lam^2)*(t*(y^3))))+
    ((144*((a^2)*lam))*(((w^3)*(t^3))*(r7*y)))))+
    ((-((384*((a^2)*lam))*((w*(t^2))*(r7*(y^2)))))+
    (((192*((a^2)*(w^2)))*(((t^3)*r6)*(r8*y)))+
    ((420*((a^2)*(w^2)))*((t^3)*((r7^2)*y))))))+
    ((((384*((a^2)*(w^2)))*((t^3)*(r8*y)))+
    (((768*((a^2)*(w^2)))*((t^3)*(y*r11)))+
    (-((192*((a^2)*(w^2)))*((t^3)*(y*r14))))))+
    (((3360*(a^2))*((w^2)*(t*(y^3))))+
    ((-(570*((a^2)*(y^4))))+
    (-((144*(a*b))*(((w^2)*(t^3))*((r8^2)*y))))))))))))

noncomputable def rawG : Term55 :=
    (.add (.add (.add (.add (.add (.add (.add (.neg (.mul (.mul (.lit 256) (.pow (.atom 2) 6)) (.mul (.pow (.atom 3) 2) (.mul (.pow (.pow (.atom 0) 2) 2) (.pow xCode2g 2)))))
    (.mul (.lit 13056) (.mul (.pow (.atom 2) 6) (.pow xCode2g 4))))
    (.add (.neg (.mul (.mul (.lit 12704) (.pow (.atom 2) 6)) (.mul (.pow xCode2g 2) xCode2g.der)))
    (.add (.neg (.mul (.mul (.lit 3232) (.pow (.atom 2) 6)) (.mul xCode2g xCode2g.der.der)))
    (.mul (.lit 1152) (.mul (.pow (.atom 2) 6) (.pow xCode2g.der 2))))))
    (.add (.add (.mul (.lit 288) (.mul (.pow (.atom 2) 6) xCode2g.der.der.der))
    (.add (.mul (.mul (.lit 18) (.pow (.atom 2) 5)) (.mul (.pow (.atom 3) 3) (.mul (.pow (.atom 4) 2) (.pow (.pow (.atom 0) 2) 4))))
    (.neg (.mul (.mul (.lit 96) (.mul (.pow (.atom 2) 5) (.pow (.atom 3) 2))) (.mul (.mul (.atom 4) W74) (.mul (.pow (.pow (.atom 0) 2) 3) xCode2g))))))
    (.add (.neg (.mul (.mul (.lit 60) (.mul (.pow (.atom 2) 5) (.pow (.atom 3) 2))) (.mul (.atom 4) (.mul (.pow (.pow (.atom 0) 2) 4) (.atom 6)))))
    (.add (.mul (.mul (.lit 96) (.pow (.atom 2) 5)) (.mul (.pow (.atom 3) 2) (.mul (.atom 4) (.pow (.pow (.atom 0) 2) 4))))
    (.mul (.mul (.lit 144) (.pow (.atom 2) 5)) (.mul (.pow (.atom 3) 2) (.mul (.pow (.pow (.atom 0) 2) 4) (.atom 5))))))))
    (.add (.add (.add (.mul (.mul (.lit 960) (.mul (.pow (.atom 2) 5) (.pow (.atom 3) 2))) (.mul (.pow (.pow (.atom 0) 2) 3) (.mul (.atom 7) xCode2g)))
    (.mul (.mul (.lit 176) (.mul (.pow (.atom 2) 5) (.atom 3))) (.mul (.pow (.atom 4) 2) (.mul (.pow (.pow (.atom 0) 2) 2) (.pow xCode2g 2)))))
    (.add (.mul (.mul (.lit 168) (.mul (.pow (.atom 2) 5) (.atom 3))) (.mul (.pow (.atom 4) 2) (.mul (.pow (.pow (.atom 0) 2) 2) xCode2g.der)))
    (.add (.neg (.mul (.mul (.lit 256) (.mul (.pow (.atom 2) 5) (.atom 3))) (.mul (.pow W74 2) (.mul (.pow (.pow (.atom 0) 2) 2) (.pow xCode2g 2)))))
    (.mul (.mul (.lit 1728) (.mul (.pow (.atom 2) 5) (.atom 3))) (.mul (.mul W74 (.pow (.pow (.atom 0) 2) 3)) (.mul (.atom 6) xCode2g))))))
    (.add (.add (.neg (.mul (.mul (.lit 4992) (.mul (.pow (.atom 2) 5) (.atom 3))) (.mul W74 (.mul (.pow (.pow (.atom 0) 2) 3) xCode2g))))
    (.add (.neg (.mul (.mul (.lit 192) (.pow (.atom 2) 5)) (.mul (.atom 3) (.mul (.pow (.pow (.atom 0) 2) 4) (.pow (.atom 6) 2)))))
    (.mul (.mul (.lit 384) (.pow (.atom 2) 5)) (.mul (.atom 3) (.mul (.pow (.pow (.atom 0) 2) 4) (.atom 6))))))
    (.add (.neg (.mul (.mul (.lit 576) (.pow (.atom 2) 5)) (.mul (.atom 3) (.mul (.pow (.pow (.atom 0) 2) 4) (.atom 9)))))
    (.add (.mul (.mul (.lit 144) (.pow (.atom 2) 5)) (.mul (.atom 3) (.mul (.pow (.pow (.atom 0) 2) 4) (.atom 12))))
    (.neg (.mul (.mul (.lit 816) (.pow (.atom 2) 5)) (.mul (.atom 3) (.pow (.pow (.atom 0) 2) 4)))))))))
    (.add (.add (.add (.add (.mul (.mul (.lit 22624) (.mul (.pow (.atom 2) 5) (.atom 3))) (.mul (.pow (.atom 0) 2) (.mul (.pow xCode2g 2) yCode2g)))
    (.neg (.mul (.mul (.lit 2272) (.mul (.pow (.atom 2) 5) (.atom 3))) (.mul (.pow (.atom 0) 2) (.mul xCode2g yCode2g.der)))))
    (.add (.neg (.mul (.mul (.lit 976) (.mul (.pow (.atom 2) 5) (.atom 3))) (.mul (.pow (.atom 0) 2) (.mul xCode2g.der yCode2g))))
    (.add (.mul (.mul (.lit 64) (.pow (.atom 2) 5)) (.mul (.atom 3) (.mul (.pow (.atom 0) 2) yCode2g.der.der)))
    (.neg (.mul (.mul (.lit 18432) (.mul (.pow (.atom 2) 5) (.atom 4))) (.mul W74 (.mul (.pow (.atom 0) 2) (.pow xCode2g 3))))))))
    (.add (.add (.mul (.mul (.lit 6944) (.mul (.pow (.atom 2) 5) (.atom 4))) (.mul (.mul W74 (.pow (.atom 0) 2)) (.mul xCode2g xCode2g.der)))
    (.add (.mul (.mul (.lit 336) (.mul (.pow (.atom 2) 5) (.atom 4))) (.mul W74 (.mul (.pow (.atom 0) 2) xCode2g.der.der)))
    (.mul (.mul (.lit 672) (.mul (.pow (.atom 2) 5) (.atom 4))) (.mul (.pow (.pow (.atom 0) 2) 2) (.mul (.atom 6) (.pow xCode2g 2))))))
    (.add (.neg (.mul (.mul (.lit 192) (.mul (.pow (.atom 2) 5) (.atom 4))) (.mul (.pow (.pow (.atom 0) 2) 2) (.mul (.atom 6) xCode2g.der))))
    (.add (.neg (.mul (.mul (.lit 288) (.pow (.atom 2) 5)) (.mul (.atom 4) (.mul (.pow (.pow (.atom 0) 2) 2) (.pow xCode2g 2)))))
    (.mul (.mul (.lit 288) (.pow (.atom 2) 5)) (.mul (.atom 4) (.mul (.pow (.pow (.atom 0) 2) 2) xCode2g.der)))))))
    (.add (.add (.add (.neg (.mul (.mul (.lit 2064) (.pow (.atom 2) 5)) (.mul (.pow (.atom 0) 2) (.mul (.atom 7) (.pow xCode2g 3)))))
    (.mul (.mul (.lit 3696) (.mul (.pow (.atom 2) 5) (.pow (.atom 0) 2))) (.mul (.atom 7) (.mul xCode2g xCode2g.der))))
    (.add (.neg (.mul (.mul (.lit 288) (.pow (.atom 2) 5)) (.mul (.pow (.atom 0) 2) (.mul (.atom 7) xCode2g.der.der))))
    (.add (.neg (.mul (.mul (.lit 36) (.mul (.pow (.atom 2) 4) (.pow (.atom 3) 3))) (.mul (.atom 4) (.mul (.pow (.pow (.atom 0) 2) 4) (.atom 8)))))
    (.mul (.mul (.lit 42) (.mul (.pow (.atom 2) 4) (.pow (.atom 3) 2))) (.mul (.pow (.atom 4) 2) (.mul (.pow W74 2) (.pow (.pow (.atom 0) 2) 4)))))))
    (.add (.add (.neg (.mul (.mul (.lit 36) (.mul (.pow (.atom 2) 4) (.pow (.atom 3) 2))) (.mul (.pow (.atom 4) 2) (.mul (.pow (.pow (.atom 0) 2) 3) yCode2g))))
    (.add (.mul (.mul (.lit 12) (.mul (.pow (.atom 2) 4) (.pow (.atom 3) 2))) (.mul (.mul (.atom 4) W74) (.mul (.pow (.pow (.atom 0) 2) 4) (.atom 7))))
    (.neg (.mul (.mul (.lit 1536) (.mul (.pow (.atom 2) 4) (.pow (.atom 3) 2))) (.mul (.mul W74 (.pow (.pow (.atom 0) 2) 3)) (.mul (.atom 8) xCode2g))))))
    (.add (.mul (.mul (.lit 456) (.mul (.pow (.atom 2) 4) (.pow (.atom 3) 2))) (.mul (.pow (.pow (.atom 0) 2) 4) (.mul (.atom 6) (.atom 8))))
    (.add (.mul (.mul (.lit 108) (.pow (.atom 2) 4)) (.mul (.pow (.atom 3) 2) (.mul (.pow (.pow (.atom 0) 2) 4) (.pow (.atom 7) 2))))
    (.neg (.mul (.mul (.lit 528) (.pow (.atom 2) 4)) (.mul (.pow (.atom 3) 2) (.mul (.pow (.pow (.atom 0) 2) 4) (.atom 8)))))))))))
    (.add (.add (.add (.add (.add (.mul (.mul (.lit 288) (.pow (.atom 2) 4)) (.mul (.pow (.atom 3) 2) (.mul (.pow (.pow (.atom 0) 2) 4) (.atom 11))))
    (.neg (.mul (.mul (.lit 144) (.pow (.atom 2) 4)) (.mul (.pow (.atom 3) 2) (.mul (.pow (.pow (.atom 0) 2) 4) (.atom 14))))))
    (.add (.neg (.mul (.mul (.lit 64) (.pow (.atom 2) 4)) (.mul (.pow (.atom 3) 2) (.mul (.pow (.pow (.atom 0) 2) 2) (.pow yCode2g 2)))))
    (.add (.neg (.mul (.mul (.lit 96) (.mul (.pow (.atom 2) 4) (.atom 3))) (.mul (.mul (.atom 4) (.pow W74 3)) (.mul (.pow (.pow (.atom 0) 2) 3) xCode2g))))
    (.neg (.mul (.mul (.lit 48) (.mul (.pow (.atom 2) 4) (.atom 3))) (.mul (.mul (.atom 4) (.pow W74 2)) (.mul (.pow (.pow (.atom 0) 2) 4) (.atom 6))))))))
    (.add (.add (.neg (.mul (.mul (.lit 24) (.mul (.pow (.atom 2) 4) (.atom 3))) (.mul (.atom 4) (.mul (.pow W74 2) (.pow (.pow (.atom 0) 2) 4)))))
    (.add (.mul (.mul (.mul (.lit 496) (.pow (.atom 2) 4)) (.mul (.atom 3) (.atom 4))) (.mul (.mul W74 (.pow (.pow (.atom 0) 2) 2)) (.mul xCode2g yCode2g)))
    (.neg (.mul (.mul (.lit 40) (.mul (.pow (.atom 2) 4) (.atom 3))) (.mul (.mul (.atom 4) W74) (.mul (.pow (.pow (.atom 0) 2) 2) yCode2g.der))))))
    (.add (.neg (.mul (.mul (.lit 240) (.mul (.pow (.atom 2) 4) (.atom 3))) (.mul (.mul (.atom 4) (.pow (.pow (.atom 0) 2) 3)) (.mul (.atom 6) yCode2g))))
    (.add (.mul (.mul (.lit 504) (.mul (.pow (.atom 2) 4) (.atom 3))) (.mul (.atom 4) (.mul (.pow (.pow (.atom 0) 2) 3) yCode2g)))
    (.neg (.mul (.mul (.lit 384) (.mul (.pow (.atom 2) 4) (.atom 3))) (.mul (.mul (.atom 4) (.pow (.pow (.atom 0) 2) 2)) (.mul (.atom 8) (.pow xCode2g 2)))))))))
    (.add (.add (.add (.mul (.mul (.lit 96) (.mul (.pow (.atom 2) 4) (.atom 3))) (.mul (.mul (.atom 4) (.pow (.pow (.atom 0) 2) 2)) (.mul (.atom 8) xCode2g.der)))
    (.neg (.mul (.mul (.lit 144) (.mul (.pow (.atom 2) 4) (.atom 3))) (.mul (.pow W74 2) (.mul (.pow (.pow (.atom 0) 2) 4) (.atom 5))))))
    (.add (.neg (.mul (.mul (.lit 384) (.mul (.pow (.atom 2) 4) (.atom 3))) (.mul (.mul (.pow W74 2) (.pow (.pow (.atom 0) 2) 3)) (.mul (.atom 7) xCode2g))))
    (.add (.mul (.mul (.lit 1032) (.mul (.pow (.atom 2) 4) (.atom 3))) (.mul (.mul W74 (.pow (.pow (.atom 0) 2) 4)) (.mul (.atom 6) (.atom 7))))
    (.neg (.mul (.mul (.lit 672) (.mul (.pow (.atom 2) 4) (.atom 3))) (.mul W74 (.mul (.pow (.pow (.atom 0) 2) 4) (.atom 7))))))))
    (.add (.add (.mul (.mul (.lit 1296) (.mul (.pow (.atom 2) 4) (.atom 3))) (.mul W74 (.mul (.pow (.pow (.atom 0) 2) 4) (.atom 10))))
    (.add (.neg (.mul (.mul (.lit 432) (.mul (.pow (.atom 2) 4) (.atom 3))) (.mul W74 (.mul (.pow (.pow (.atom 0) 2) 4) (.atom 13)))))
    (.neg (.mul (.mul (.lit 120) (.mul (.pow (.atom 2) 4) (.atom 3))) (.mul (.pow (.pow (.atom 0) 2) 3) (.mul (.atom 5) yCode2g))))))
    (.add (.neg (.mul (.mul (.lit 336) (.mul (.pow (.atom 2) 4) (.atom 3))) (.mul (.mul (.pow (.pow (.atom 0) 2) 2) (.atom 7)) (.mul xCode2g yCode2g))))
    (.add (.neg (.mul (.mul (.lit 216) (.mul (.pow (.atom 2) 4) (.atom 3))) (.mul (.pow (.pow (.atom 0) 2) 2) (.mul (.atom 7) yCode2g.der))))
    (.neg (.mul (.mul (.lit 96) (.mul (.pow (.atom 2) 4) (.pow (.atom 4) 2))) (.mul (.pow W74 2) (.mul (.pow (.pow (.atom 0) 2) 2) (.pow xCode2g 2))))))))))
    (.add (.add (.add (.add (.mul (.mul (.lit 112) (.mul (.pow (.atom 2) 4) (.pow (.atom 4) 2))) (.mul (.pow W74 2) (.mul (.pow (.pow (.atom 0) 2) 2) xCode2g.der)))
    (.mul (.mul (.lit 120) (.mul (.pow (.atom 2) 4) (.pow (.atom 4) 2))) (.mul (.mul W74 (.pow (.pow (.atom 0) 2) 3)) (.mul (.atom 6) xCode2g))))
    (.add (.neg (.mul (.mul (.lit 240) (.mul (.pow (.atom 2) 4) (.pow (.atom 4) 2))) (.mul W74 (.mul (.pow (.pow (.atom 0) 2) 3) xCode2g))))
    (.add (.neg (.mul (.mul (.lit 1104) (.mul (.pow (.atom 2) 4) (.pow (.atom 4) 2))) (.mul (.pow (.atom 0) 2) (.mul (.pow xCode2g 2) yCode2g))))
    (.mul (.mul (.lit 752) (.mul (.pow (.atom 2) 4) (.pow (.atom 4) 2))) (.mul (.pow (.atom 0) 2) (.mul xCode2g yCode2g.der))))))
    (.add (.add (.mul (.mul (.lit 72) (.mul (.pow (.atom 2) 4) (.pow (.atom 4) 2))) (.mul (.pow (.atom 0) 2) (.mul xCode2g.der yCode2g)))
    (.add (.neg (.mul (.mul (.lit 48) (.pow (.atom 2) 4)) (.mul (.pow (.atom 4) 2) (.mul (.pow (.atom 0) 2) yCode2g.der.der))))
    (.neg (.mul (.mul (.lit 72) (.mul (.pow (.atom 2) 4) (.atom 4))) (.mul (.mul W74 (.pow (.pow (.atom 0) 2) 3)) (.mul (.atom 5) xCode2g))))))
    (.add (.neg (.mul (.mul (.lit 672) (.mul (.pow (.atom 2) 4) (.atom 4))) (.mul (.mul W74 (.pow (.pow (.atom 0) 2) 2)) (.mul (.atom 7) (.pow xCode2g 2)))))
    (.add (.mul (.mul (.lit 144) (.mul (.pow (.atom 2) 4) (.atom 4))) (.mul (.mul W74 (.pow (.pow (.atom 0) 2) 2)) (.mul (.atom 7) xCode2g.der)))
    (.mul (.mul (.lit 384) (.mul (.pow (.atom 2) 4) (.pow W74 3))) (.mul (.pow (.pow (.atom 0) 2) 3) (.mul (.atom 6) xCode2g)))))))
    (.add (.add (.add (.neg (.mul (.mul (.lit 672) (.pow (.atom 2) 4)) (.mul (.pow W74 3) (.mul (.pow (.pow (.atom 0) 2) 3) xCode2g))))
    (.mul (.mul (.lit 528) (.pow (.atom 2) 4)) (.mul (.pow W74 2) (.mul (.pow (.pow (.atom 0) 2) 4) (.pow (.atom 6) 2)))))
    (.add (.neg (.mul (.mul (.lit 336) (.pow (.atom 2) 4)) (.mul (.pow W74 2) (.mul (.pow (.pow (.atom 0) 2) 4) (.atom 6)))))
    (.add (.mul (.mul (.lit 1152) (.pow (.atom 2) 4)) (.mul (.pow W74 2) (.mul (.pow (.pow (.atom 0) 2) 4) (.atom 9))))
    (.neg (.mul (.mul (.lit 432) (.pow (.atom 2) 4)) (.mul (.pow W74 2) (.mul (.pow (.pow (.atom 0) 2) 4) (.atom 12))))))))
    (.add (.add (.mul (.mul (.lit 240) (.pow (.atom 2) 4)) (.mul (.pow W74 2) (.pow (.pow (.atom 0) 2) 4)))
    (.add (.mul (.mul (.lit 84832) (.mul (.pow (.atom 2) 4) (.pow W74 2))) (.mul (.pow (.atom 0) 2) (.mul (.pow xCode2g 2) yCode2g)))
    (.neg (.mul (.mul (.lit 12448) (.mul (.pow (.atom 2) 4) (.pow W74 2))) (.mul (.pow (.atom 0) 2) (.mul xCode2g yCode2g.der))))))
    (.add (.neg (.mul (.mul (.lit 6144) (.mul (.pow (.atom 2) 4) (.pow W74 2))) (.mul (.pow (.atom 0) 2) (.mul xCode2g.der yCode2g))))
    (.add (.mul (.mul (.lit 848) (.pow (.atom 2) 4)) (.mul (.pow W74 2) (.mul (.pow (.atom 0) 2) yCode2g.der.der)))
    (.mul (.mul (.lit 48) (.mul (.pow (.atom 2) 4) W74)) (.mul (.pow (.pow (.atom 0) 2) 3) (.mul xCode2g (.atom 16)))))))))))
    (.add (.add (.add (.add (.add (.add (.mul (.mul (.lit 896) (.mul (.pow (.atom 2) 4) W74)) (.mul (.mul (.pow (.pow (.atom 0) 2) 2) (.atom 6)) (.mul xCode2g yCode2g)))
    (.neg (.mul (.mul (.lit 680) (.mul (.pow (.atom 2) 4) W74)) (.mul (.pow (.pow (.atom 0) 2) 2) (.mul (.atom 6) yCode2g.der)))))
    (.add (.neg (.mul (.mul (.lit 3232) (.mul (.pow (.atom 2) 4) W74)) (.mul (.pow (.pow (.atom 0) 2) 2) (.mul xCode2g yCode2g))))
    (.add (.mul (.mul (.lit 1992) (.pow (.atom 2) 4)) (.mul W74 (.mul (.pow (.pow (.atom 0) 2) 2) yCode2g.der)))
    (.mul (.mul (.lit 480) (.pow (.atom 2) 4)) (.mul (.pow (.pow (.atom 0) 2) 3) (.mul (.pow (.atom 6) 2) yCode2g))))))
    (.add (.add (.neg (.mul (.mul (.lit 912) (.pow (.atom 2) 4)) (.mul (.pow (.pow (.atom 0) 2) 3) (.mul (.atom 6) yCode2g))))
    (.add (.mul (.mul (.lit 768) (.pow (.atom 2) 4)) (.mul (.pow (.pow (.atom 0) 2) 3) (.mul yCode2g (.atom 9))))
    (.neg (.mul (.mul (.lit 288) (.pow (.atom 2) 4)) (.mul (.pow (.pow (.atom 0) 2) 3) (.mul yCode2g (.atom 12)))))))
    (.add (.mul (.mul (.lit 1056) (.pow (.atom 2) 4)) (.mul (.pow (.pow (.atom 0) 2) 3) yCode2g))
    (.add (.neg (.mul (.mul (.lit 49992) (.pow (.atom 2) 4)) (.mul (.pow xCode2g 2) (.pow yCode2g 2))))
    (.mul (.mul (.lit 16784) (.pow (.atom 2) 4)) (.mul xCode2g (.mul yCode2g yCode2g.der)))))))
    (.add (.add (.add (.mul (.mul (.lit 3840) (.pow (.atom 2) 4)) (.mul xCode2g.der (.pow yCode2g 2)))
    (.neg (.mul (.mul (.lit 1128) (.pow (.atom 2) 4)) (.mul yCode2g yCode2g.der.der))))
    (.add (.neg (.mul (.lit 504) (.mul (.pow (.atom 2) 4) (.pow yCode2g.der 2))))
    (.add (.neg (.mul (.mul (.lit 144) (.pow (.atom 2) 3)) (.mul (.pow (.atom 3) 3) (.mul (.pow (.pow (.atom 0) 2) 4) (.pow (.atom 8) 2)))))
    (.neg (.mul (.mul (.lit 96) (.mul (.pow (.atom 2) 3) (.pow (.atom 3) 2))) (.mul (.mul (.atom 4) (.pow W74 2)) (.mul (.pow (.pow (.atom 0) 2) 4) (.atom 8))))))))
    (.add (.add (.mul (.mul (.lit 240) (.mul (.pow (.atom 2) 3) (.pow (.atom 3) 2))) (.mul (.mul (.atom 4) (.pow (.pow (.atom 0) 2) 3)) (.mul (.atom 8) yCode2g)))
    (.add (.neg (.mul (.mul (.lit 912) (.mul (.pow (.atom 2) 3) (.pow (.atom 3) 2))) (.mul (.mul W74 (.pow (.pow (.atom 0) 2) 4)) (.mul (.atom 7) (.atom 8)))))
    (.mul (.mul (.lit 432) (.mul (.pow (.atom 2) 3) (.pow (.atom 3) 2))) (.mul W74 (.mul (.pow (.pow (.atom 0) 2) 4) (.atom 15))))))
    (.add (.mul (.mul (.lit 24) (.mul (.pow (.atom 2) 3) (.atom 3))) (.mul (.pow (.atom 4) 2) (.mul (.pow W74 4) (.pow (.pow (.atom 0) 2) 4))))
    (.add (.mul (.mul (.lit 12) (.mul (.pow (.atom 2) 3) (.atom 3))) (.mul (.mul (.pow (.atom 4) 2) (.pow W74 2)) (.mul (.pow (.pow (.atom 0) 2) 3) yCode2g)))
    (.neg (.mul (.mul (.mul (.lit 72) (.pow (.atom 2) 3)) (.mul (.atom 3) (.pow (.atom 4) 2))) (.mul (.mul W74 (.pow (.pow (.atom 0) 2) 3)) (.mul (.atom 8) xCode2g)))))))))
    (.add (.add (.add (.add (.mul (.mul (.lit 42) (.mul (.pow (.atom 2) 3) (.atom 3))) (.mul (.pow (.atom 4) 2) (.mul (.pow (.pow (.atom 0) 2) 2) (.pow yCode2g 2))))
    (.neg (.mul (.mul (.lit 96) (.mul (.pow (.atom 2) 3) (.atom 3))) (.mul (.mul (.atom 4) (.pow W74 3)) (.mul (.pow (.pow (.atom 0) 2) 4) (.atom 7))))))
    (.add (.mul (.mul (.mul (.lit 348) (.pow (.atom 2) 3)) (.mul (.atom 3) (.atom 4))) (.mul (.mul W74 (.pow (.pow (.atom 0) 2) 3)) (.mul (.atom 7) yCode2g)))
    (.add (.neg (.mul (.mul (.lit 192) (.mul (.pow (.atom 2) 3) (.atom 3))) (.mul (.mul (.pow W74 3) (.pow (.pow (.atom 0) 2) 3)) (.mul (.atom 8) xCode2g))))
    (.neg (.mul (.mul (.lit 768) (.mul (.pow (.atom 2) 3) (.atom 3))) (.mul (.mul (.pow W74 2) (.pow (.pow (.atom 0) 2) 4)) (.mul (.atom 6) (.atom 8))))))))
    (.add (.add (.neg (.mul (.mul (.lit 612) (.mul (.pow (.atom 2) 3) (.atom 3))) (.mul (.pow W74 2) (.mul (.pow (.pow (.atom 0) 2) 4) (.pow (.atom 7) 2)))))
    (.add (.neg (.mul (.mul (.lit 240) (.mul (.pow (.atom 2) 3) (.atom 3))) (.mul (.pow W74 2) (.mul (.pow (.pow (.atom 0) 2) 4) (.atom 8)))))
    (.neg (.mul (.mul (.lit 1440) (.mul (.pow (.atom 2) 3) (.atom 3))) (.mul (.pow W74 2) (.mul (.pow (.pow (.atom 0) 2) 4) (.atom 11)))))))
    (.add (.mul (.mul (.lit 432) (.mul (.pow (.atom 2) 3) (.atom 3))) (.mul (.pow W74 2) (.mul (.pow (.pow (.atom 0) 2) 4) (.atom 14))))
    (.add (.neg (.mul (.mul (.lit 64) (.mul (.pow (.atom 2) 3) (.atom 3))) (.mul (.pow W74 2) (.mul (.pow (.pow (.atom 0) 2) 2) (.pow yCode2g 2)))))
    (.neg (.mul (.mul (.mul (.lit 736) (.pow (.atom 2) 3)) (.mul (.atom 3) W74)) (.mul (.mul (.pow (.pow (.atom 0) 2) 2) (.atom 8)) (.mul xCode2g yCode2g))))))))
    (.add (.add (.add (.mul (.mul (.lit 424) (.mul (.pow (.atom 2) 3) (.atom 3))) (.mul (.mul W74 (.pow (.pow (.atom 0) 2) 2)) (.mul (.atom 8) yCode2g.der)))
    (.neg (.mul (.mul (.lit 480) (.mul (.pow (.atom 2) 3) (.atom 3))) (.mul (.mul (.pow (.pow (.atom 0) 2) 3) (.atom 6)) (.mul (.atom 8) yCode2g)))))
    (.add (.neg (.mul (.mul (.lit 120) (.mul (.pow (.atom 2) 3) (.atom 3))) (.mul (.pow (.pow (.atom 0) 2) 3) (.mul (.pow (.atom 7) 2) yCode2g))))
    (.add (.mul (.mul (.lit 624) (.mul (.pow (.atom 2) 3) (.atom 3))) (.mul (.pow (.pow (.atom 0) 2) 3) (.mul (.atom 8) yCode2g)))
    (.neg (.mul (.mul (.lit 192) (.mul (.pow (.atom 2) 3) (.atom 3))) (.mul (.pow (.pow (.atom 0) 2) 3) (.mul yCode2g (.atom 11))))))))
    (.add (.add (.mul (.mul (.lit 96) (.mul (.pow (.atom 2) 3) (.atom 3))) (.mul (.pow (.pow (.atom 0) 2) 3) (.mul yCode2g (.atom 14))))
    (.add (.mul (.mul (.lit 1188) (.pow (.atom 2) 3)) (.mul (.atom 3) (.mul (.pow (.atom 0) 2) (.pow yCode2g 3))))
    (.neg (.mul (.mul (.lit 48) (.mul (.pow (.atom 2) 3) (.pow (.atom 4) 3))) (.mul (.pow W74 3) (.mul (.pow (.pow (.atom 0) 2) 3) xCode2g))))))
    (.add (.mul (.mul (.lit 72) (.mul (.pow (.atom 2) 3) (.pow (.atom 4) 3))) (.mul (.mul W74 (.pow (.pow (.atom 0) 2) 2)) (.mul xCode2g yCode2g)))
    (.add (.mul (.mul (.lit 12) (.mul (.pow (.atom 2) 3) (.pow (.atom 4) 3))) (.mul W74 (.mul (.pow (.pow (.atom 0) 2) 2) yCode2g.der)))
    (.neg (.mul (.mul (.lit 132) (.mul (.pow (.atom 2) 3) (.pow (.atom 4) 2))) (.mul (.mul (.pow W74 2) (.pow (.pow (.atom 0) 2) 3)) (.mul (.atom 7) xCode2g))))))))))
    (.add (.add (.add (.add (.add (.neg (.mul (.mul (.lit 96) (.mul (.pow (.atom 2) 3) (.atom 4))) (.mul (.pow W74 4) (.mul (.pow (.pow (.atom 0) 2) 4) (.atom 6)))))
    (.mul (.mul (.lit 96) (.pow (.atom 2) 3)) (.mul (.atom 4) (.mul (.pow W74 4) (.pow (.pow (.atom 0) 2) 4)))))
    (.add (.neg (.mul (.mul (.lit 1152) (.mul (.pow (.atom 2) 3) (.atom 4))) (.mul (.mul (.pow W74 3) (.pow (.pow (.atom 0) 2) 2)) (.mul xCode2g yCode2g))))
    (.add (.mul (.mul (.lit 336) (.mul (.pow (.atom 2) 3) (.atom 4))) (.mul (.pow W74 3) (.mul (.pow (.pow (.atom 0) 2) 2) yCode2g.der)))
    (.neg (.mul (.mul (.lit 96) (.mul (.pow (.atom 2) 3) (.atom 4))) (.mul (.mul (.pow W74 2) (.pow (.pow (.atom 0) 2) 3)) (.mul (.atom 6) yCode2g)))))))
    (.add (.add (.neg (.mul (.mul (.lit 24) (.mul (.pow (.atom 2) 3) (.atom 4))) (.mul (.pow W74 2) (.mul (.pow (.pow (.atom 0) 2) 3) yCode2g))))
    (.add (.mul (.mul (.lit 4416) (.mul (.pow (.atom 2) 3) (.atom 4))) (.mul (.mul W74 (.pow (.atom 0) 2)) (.mul xCode2g (.pow yCode2g 2))))
    (.neg (.mul (.mul (.lit 1000) (.mul (.pow (.atom 2) 3) (.atom 4))) (.mul (.mul W74 (.pow (.atom 0) 2)) (.mul yCode2g yCode2g.der))))))
    (.add (.mul (.mul (.lit 456) (.mul (.pow (.atom 2) 3) (.atom 4))) (.mul (.pow (.pow (.atom 0) 2) 2) (.mul (.atom 6) (.pow yCode2g 2))))
    (.add (.neg (.mul (.mul (.lit 1260) (.pow (.atom 2) 3)) (.mul (.atom 4) (.mul (.pow (.pow (.atom 0) 2) 2) (.pow yCode2g 2)))))
    (.neg (.mul (.mul (.lit 408) (.mul (.pow (.atom 2) 3) (.pow W74 3))) (.mul (.pow (.pow (.atom 0) 2) 4) (.mul (.atom 6) (.atom 7)))))))))
    (.add (.add (.add (.mul (.mul (.lit 48) (.pow (.atom 2) 3)) (.mul (.pow W74 3) (.mul (.pow (.pow (.atom 0) 2) 4) (.atom 7))))
    (.neg (.mul (.mul (.lit 432) (.pow (.atom 2) 3)) (.mul (.pow W74 3) (.mul (.pow (.pow (.atom 0) 2) 4) (.atom 10))))))
    (.add (.mul (.mul (.lit 144) (.pow (.atom 2) 3)) (.mul (.pow W74 3) (.mul (.pow (.pow (.atom 0) 2) 4) (.atom 13))))
    (.add (.mul (.mul (.lit 24) (.mul (.pow (.atom 2) 3) (.pow W74 2))) (.mul (.pow (.pow (.atom 0) 2) 3) (.mul (.atom 5) yCode2g)))
    (.neg (.mul (.mul (.lit 2016) (.mul (.pow (.atom 2) 3) (.pow W74 2))) (.mul (.mul (.pow (.pow (.atom 0) 2) 2) (.atom 7)) (.mul xCode2g yCode2g)))))))
    (.add (.add (.mul (.mul (.lit 588) (.mul (.pow (.atom 2) 3) (.pow W74 2))) (.mul (.pow (.pow (.atom 0) 2) 2) (.mul (.atom 7) yCode2g.der)))
    (.add (.neg (.mul (.mul (.lit 1032) (.mul (.pow (.atom 2) 3) W74)) (.mul (.mul (.pow (.pow (.atom 0) 2) 3) (.atom 6)) (.mul (.atom 7) yCode2g))))
    (.mul (.mul (.lit 936) (.mul (.pow (.atom 2) 3) W74)) (.mul (.pow (.pow (.atom 0) 2) 3) (.mul (.atom 7) yCode2g)))))
    (.add (.neg (.mul (.mul (.lit 864) (.mul (.pow (.atom 2) 3) W74)) (.mul (.pow (.pow (.atom 0) 2) 3) (.mul yCode2g (.atom 10)))))
    (.add (.mul (.mul (.lit 288) (.mul (.pow (.atom 2) 3) W74)) (.mul (.pow (.pow (.atom 0) 2) 3) (.mul yCode2g (.atom 13))))
    (.mul (.mul (.lit 180) (.pow (.atom 2) 3)) (.mul (.pow (.pow (.atom 0) 2) 2) (.mul (.atom 5) (.pow yCode2g 2)))))))))
    (.add (.add (.add (.add (.mul (.mul (.lit 996) (.mul (.pow (.atom 2) 3) (.pow (.atom 0) 2))) (.mul (.atom 7) (.mul xCode2g (.pow yCode2g 2))))
    (.mul (.mul (.lit 36) (.mul (.pow (.atom 2) 3) (.pow (.atom 0) 2))) (.mul (.atom 7) (.mul yCode2g yCode2g.der))))
    (.add (.mul (.mul (.lit 360) (.mul (.pow (.atom 2) 2) (.pow (.atom 3) 2))) (.mul (.pow W74 2) (.mul (.pow (.pow (.atom 0) 2) 4) (.pow (.atom 8) 2))))
    (.add (.mul (.mul (.lit 144) (.mul (.pow (.atom 2) 2) (.pow (.atom 3) 2))) (.mul (.pow (.pow (.atom 0) 2) 3) (.mul (.pow (.atom 8) 2) yCode2g)))
    (.mul (.mul (.lit 48) (.mul (.pow (.atom 2) 2) (.atom 3))) (.mul (.mul (.atom 4) (.pow W74 4)) (.mul (.pow (.pow (.atom 0) 2) 4) (.atom 8)))))))
    (.add (.add (.mul (.mul (.mul (.lit 48) (.pow (.atom 2) 2)) (.mul (.atom 3) (.atom 4))) (.mul (.mul (.pow W74 2) (.pow (.pow (.atom 0) 2) 3)) (.mul (.atom 8) yCode2g)))
    (.add (.neg (.mul (.mul (.lit 240) (.mul (.pow (.atom 2) 2) (.atom 3))) (.mul (.mul (.atom 4) (.pow (.pow (.atom 0) 2) 2)) (.mul (.atom 8) (.pow yCode2g 2)))))
    (.mul (.mul (.lit 312) (.mul (.pow (.atom 2) 2) (.atom 3))) (.mul (.mul (.pow W74 3) (.pow (.pow (.atom 0) 2) 4)) (.mul (.atom 7) (.atom 8))))))
    (.add (.neg (.mul (.mul (.lit 144) (.mul (.pow (.atom 2) 2) (.atom 3))) (.mul (.pow W74 3) (.mul (.pow (.pow (.atom 0) 2) 4) (.atom 15)))))
    (.add (.mul (.mul (.mul (.lit 768) (.pow (.atom 2) 2)) (.mul (.atom 3) W74)) (.mul (.mul (.pow (.pow (.atom 0) 2) 3) (.atom 7)) (.mul (.atom 8) yCode2g)))
    (.neg (.mul (.mul (.lit 288) (.mul (.pow (.atom 2) 2) (.atom 3))) (.mul (.mul W74 (.pow (.pow (.atom 0) 2) 3)) (.mul yCode2g (.atom 15)))))))))
    (.add (.add (.add (.mul (.mul (.lit 72) (.mul (.pow (.atom 2) 2) (.pow (.atom 4) 2))) (.mul (.pow W74 2) (.mul (.pow (.pow (.atom 0) 2) 2) (.pow yCode2g 2))))
    (.add (.mul (.mul (.lit 114) (.pow (.atom 2) 2)) (.mul (.pow (.atom 4) 2) (.mul (.pow (.atom 0) 2) (.pow yCode2g 3))))
    (.mul (.mul (.lit 144) (.mul (.pow (.atom 2) 2) (.atom 4))) (.mul (.mul (.pow W74 3) (.pow (.pow (.atom 0) 2) 3)) (.mul (.atom 7) yCode2g)))))
    (.add (.neg (.mul (.mul (.lit 384) (.mul (.pow (.atom 2) 2) (.atom 4))) (.mul (.mul W74 (.pow (.pow (.atom 0) 2) 2)) (.mul (.atom 7) (.pow yCode2g 2)))))
    (.add (.mul (.mul (.lit 192) (.mul (.pow (.atom 2) 2) (.pow W74 2))) (.mul (.mul (.pow (.pow (.atom 0) 2) 3) (.atom 6)) (.mul (.atom 8) yCode2g)))
    (.mul (.mul (.lit 420) (.mul (.pow (.atom 2) 2) (.pow W74 2))) (.mul (.pow (.pow (.atom 0) 2) 3) (.mul (.pow (.atom 7) 2) yCode2g))))))
    (.add (.add (.mul (.mul (.lit 384) (.mul (.pow (.atom 2) 2) (.pow W74 2))) (.mul (.pow (.pow (.atom 0) 2) 3) (.mul (.atom 8) yCode2g)))
    (.add (.mul (.mul (.lit 768) (.mul (.pow (.atom 2) 2) (.pow W74 2))) (.mul (.pow (.pow (.atom 0) 2) 3) (.mul yCode2g (.atom 11))))
    (.neg (.mul (.mul (.lit 192) (.mul (.pow (.atom 2) 2) (.pow W74 2))) (.mul (.pow (.pow (.atom 0) 2) 3) (.mul yCode2g (.atom 14)))))))
    (.add (.mul (.mul (.lit 3360) (.pow (.atom 2) 2)) (.mul (.pow W74 2) (.mul (.pow (.atom 0) 2) (.pow yCode2g 3))))
    (.add (.neg (.mul (.lit 570) (.mul (.pow (.atom 2) 2) (.pow yCode2g 4))))
    (.neg (.mul (.mul (.lit 144) (.mul (.atom 2) (.atom 3))) (.mul (.mul (.pow W74 2) (.pow (.pow (.atom 0) 2) 3)) (.mul (.pow (.atom 8) 2) yCode2g))))))))))))

noncomputable def remG : Term55 :=
    .sub (.mul (.pow (.atom 0) 2) remG2l) rawG

end QSR.Integration.Ord.AxisField.Lower.FourthAT
