import Integral2k
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 650000000
set_option maxRecDepth 190000
attribute [local instance] czW1f

noncomputable def unscaledH2l {F : Type} [Field F] (a b lam w t r5 r6 r7 r8 x p f j y v g i : F) : F :=
    ((((((((84*((a^4)*b))*(lam*(t*(x^2))))+
    ((72*((a^4)*b))*(lam*(t*p))))+
    ((-((3328*(a^4))*(w*(x^3))))+
    ((3824*(a^4))*(w*(x*p)))))+
    ((((216*(a^4))*(w*f))+
    (-((48*(a^4))*(t*(r6*(x^2))))))+
    ((-((288*(a^4))*(t*(r6*p))))+
    ((-((96*(a^4))*(t*(x^2))))+
    ((160*(a^4))*(t*p))))))+
    ((((-(1248*((a^4)*(x^4))))+
    ((2704*(a^4))*((x^2)*p)))+
    ((-((752*(a^4))*(x*f)))+
    ((-(752*((a^4)*(p^2))))+
    (-(48*((a^4)*j))))))+
    ((((6*((a^3)*(b^2)))*(lam*((t^2)*y)))+
    ((12*((a^3)*b))*((t^2)*(r6*y))))+
    ((-((48*(a^3))*(b*((t^2)*y))))+
    (((24*((a^3)*b))*(t*(r8*(x^2))))+
    ((144*((a^3)*b))*(t*(r8*p))))))))+
    (((((-((24*((a^3)*b))*(t*((x^2)*y))))+
    (-((48*((a^3)*b))*(t*(x*v)))))+
    (((48*((a^3)*b))*(t*(p*y)))+
    (((240*((a^3)*lam))*((w^2)*(t*(x^2))))+
    (-((96*((a^3)*lam))*(w*((t^2)*x)))))))+
    (((-((384*((a^3)*lam))*((w*t)*(x*p))))+
    (-((240*(a^3))*(lam*((x^2)*y)))))+
    ((-((48*(a^3))*(lam*(x*v))))+
    (((48*(a^3))*(lam*(p*y)))+
    ((216*((a^3)*w))*(t*(r7*p)))))))+
    (((((36*(a^3))*((t^2)*(r7*x)))+
    ((144*((a^3)*t))*(r7*(x*p))))+
    ((-((24*((a^2)*(b^2)))*((t^2)*(r8*y))))+
    (((6*((a^2)*b))*((lam*(w^2))*((t^2)*y)))+
    ((21*((a^2)*b))*(lam*(t*(y^2)))))))+
    (((-((36*((a^2)*b))*((w*(t^2))*(r7*y))))+
    ((18*((a^2)*(lam^2)))*(w*(t*v))))+
    ((-((24*((a^2)*(w^2)))*((t^2)*(r6*y))))+
    (((24*(a^2))*((w^2)*((t^2)*y)))+
    (-((120*((a^2)*(w^2)))*(t*((x^2)*y))))))))))+
    ((((((-((120*((a^2)*(w^2)))*(t*(x*v))))+
    ((120*((a^2)*(w^2)))*(t*(p*y))))+
    (((120*((a^2)*w))*((t^2)*(x*y)))+
    ((12*(a^2))*(w*((t^2)*v)))))+
    ((((168*((a^2)*w))*(t*((x^2)*v)))+
    ((144*((a^2)*w))*((t*x)*(p*y))))+
    (((120*((a^2)*w))*(t*(x*g)))+
    ((-((120*((a^2)*w))*(t*(f*y))))+
    (-((544*(a^2))*(w*(x*(y^2)))))))))+
    (((((584*(a^2))*(w*(y*v)))+
    ((96*(a^2))*((t^2)*((x^2)*y))))+
    (((24*(a^2))*((t^2)*(x*v)))+
    (((48*(a^2))*((t^2)*(p*y)))+
    (-((12*(a^2))*((t^2)*g))))))+
    (((-((12*(a^2))*(t*(r6*(y^2)))))+
    (-((96*(a^2))*(t*((x^2)*g)))))+
    ((-((96*((a^2)*t))*(x*(p*v))))+
    (((96*((a^2)*t))*(x*(f*y)))+
    (-((48*(a^2))*(t*(x*i)))))))))+
    ((((((96*(a^2))*(t*((p^2)*y)))+
    (-((48*(a^2))*(t*(p*g)))))+
    (((48*(a^2))*(t*(f*v)))+
    (((48*(a^2))*(t*(j*y)))+
    ((36*(a^2))*(t*(y^2))))))+
    (((-((192*(a^2))*((x^2)*(y^2))))+
    ((616*(a^2))*(x*(y*v))))+
    ((-((36*(a^2))*(p*(y^2))))+
    ((-((164*(a^2))*(y*g)))+
    (-(140*((a^2)*(v^2))))))))+
    (((((12*(a*b))*(((w^2)*(t^2))*(r8*y)))+
    ((6*(a*b))*(t*(r8*(y^2)))))+
    ((-((6*a)*(b*(t*(y^3)))))+
    (((60*(a*lam))*((w^2)*(t*(y^2))))+
    (-((96*(a*lam))*((w*t)*(y*v)))))))+
    (((-((60*a)*(lam*(y^3))))+
    ((36*(a*t))*(r7*(y*v))))+
    ((-((30*(w^2))*(t*(y^3))))+
    (((78*w)*(t*((y^2)*v)))+
    (30*(y^4)))))))))

noncomputable def scaledH2l {F : Type} [Field F] (a b lam w t r5 r6 r7 r8 x P N J y v g i e : F) : F :=
    ((((((((84*((a^4)*b))*((lam*t)*((x^2)*(e^3))))+
    ((72*((a^4)*b))*((lam*t)*(P*(e^3)))))+
    ((-((3328*(a^4))*(w*((x^3)*(e^3)))))+
    ((3824*((a^4)*w))*(x*(P*(e^3))))))+
    ((((216*(a^4))*(w*(N*(e^3))))+
    (-((48*((a^4)*t))*(r6*((x^2)*(e^3))))))+
    ((-((288*((a^4)*t))*(r6*(P*(e^3)))))+
    ((-((96*(a^4))*(t*((x^2)*(e^3)))))+
    ((160*(a^4))*(t*(P*(e^3))))))))+
    ((((-((1248*(a^4))*((x^4)*(e^2))))+
    ((2704*(a^4))*((x^2)*(P*(e^2)))))+
    ((-((752*(a^4))*(x*(N*(e^2)))))+
    ((-((752*(a^4))*((P^2)*(e^2))))+
    (-((48*(a^4))*(J*(e^2)))))))+
    ((((6*((a^3)*(b^2)))*((lam*(t^2))*(y*(e^3))))+
    ((12*((a^3)*b))*(((t^2)*r6)*(y*(e^3)))))+
    ((-((48*((a^3)*b))*((t^2)*(y*(e^3)))))+
    (((24*((a^3)*b))*((t*r8)*((x^2)*(e^3))))+
    ((144*((a^3)*b))*((t*r8)*(P*(e^3)))))))))+
    (((((-((24*((a^3)*b))*((t*(x^2))*(y*(e^2)))))+
    (-((48*((a^3)*b))*((t*x)*(v*(e^2))))))+
    (((48*((a^3)*b))*((t*P)*(y*(e^2))))+
    (((240*((a^3)*lam))*(((w^2)*t)*((x^2)*(e^3))))+
    (-((96*((a^3)*lam))*((w*(t^2))*(x*(e^3))))))))+
    (((-(((384*(a^3))*(lam*w))*((t*x)*(P*(e^2)))))+
    (-((240*((a^3)*lam))*((x^2)*(y*(e^3))))))+
    ((-((48*((a^3)*lam))*(x*(v*(e^3)))))+
    (((48*((a^3)*lam))*(P*(y*(e^3))))+
    ((216*((a^3)*w))*((t*r7)*(P*(e^3))))))))+
    (((((36*((a^3)*(t^2)))*(r7*(x*(e^3))))+
    ((144*((a^3)*t))*((r7*x)*(P*(e^2)))))+
    ((-((24*((a^2)*(b^2)))*(((t^2)*r8)*(y*(e^3)))))+
    ((((6*(a^2))*(b*lam))*(((w^2)*(t^2))*(y*(e^3))))+
    ((21*((a^2)*b))*((lam*t)*((y^2)*(e^3)))))))+
    (((-(((36*(a^2))*(b*w))*(((t^2)*r7)*(y*(e^3)))))+
    ((18*((a^2)*(lam^2)))*((w*t)*(v*(e^3)))))+
    ((-((24*((a^2)*(w^2)))*(((t^2)*r6)*(y*(e^3)))))+
    (((24*((a^2)*(w^2)))*((t^2)*(y*(e^3))))+
    (-((120*((a^2)*(w^2)))*((t*(x^2))*(y*(e^2)))))))))))+
    ((((((-((120*((a^2)*(w^2)))*((t*x)*(v*(e^2)))))+
    ((120*((a^2)*(w^2)))*((t*P)*(y*(e^2)))))+
    (((120*((a^2)*w))*(((t^2)*x)*(y*(e^2))))+
    ((12*((a^2)*w))*((t^2)*(v*(e^2))))))+
    ((((168*((a^2)*w))*((t*(x^2))*(v*e)))+
    (((144*(a^2))*(w*t))*((x*P)*(y*e))))+
    (((120*((a^2)*w))*((t*x)*(g*e)))+
    ((-((120*((a^2)*w))*((t*N)*(y*e))))+
    (-((544*((a^2)*w))*(x*((y^2)*(e^3)))))))))+
    (((((584*((a^2)*w))*(y*(v*(e^3))))+
    ((96*((a^2)*(t^2)))*((x^2)*(y*e))))+
    (((24*((a^2)*(t^2)))*(x*(v*e)))+
    (((48*((a^2)*(t^2)))*(P*(y*e)))+
    (-((12*(a^2))*((t^2)*(g*e)))))))+
    (((-((12*((a^2)*t))*(r6*((y^2)*(e^3)))))+
    (-((96*(a^2))*(t*((x^2)*g)))))+
    ((-((96*((a^2)*t))*(x*(P*v))))+
    (((96*((a^2)*t))*(x*(N*y)))+
    (-((48*(a^2))*(t*(x*i)))))))))+
    ((((((96*(a^2))*(t*((P^2)*y)))+
    (-((48*(a^2))*(t*(P*g)))))+
    (((48*(a^2))*(t*(N*v)))+
    (((48*(a^2))*(t*(J*y)))+
    ((36*(a^2))*(t*((y^2)*(e^3)))))))+
    (((-((192*(a^2))*((x^2)*((y^2)*(e^2)))))+
    ((616*((a^2)*x))*(y*(v*(e^2)))))+
    ((-((36*(a^2))*(P*((y^2)*(e^2)))))+
    ((-((164*(a^2))*(y*(g*(e^2)))))+
    (-((140*(a^2))*((v^2)*(e^2))))))))+
    ((((((12*a)*(b*(w^2)))*(((t^2)*r8)*(y*(e^3))))+
    ((6*(a*b))*((t*r8)*((y^2)*(e^3)))))+
    ((-((6*(a*b))*(t*((y^3)*(e^2)))))+
    (((60*(a*lam))*(((w^2)*t)*((y^2)*(e^3))))+
    (-(((96*a)*(lam*w))*((t*y)*(v*(e^2))))))))+
    (((-((60*a)*(lam*((y^3)*(e^3)))))+
    ((36*(a*t))*((r7*y)*(v*(e^2)))))+
    ((-((30*(w^2))*(t*((y^3)*(e^2)))))+
    (((78*(w*t))*((y^2)*(v*e)))+
    (30*((y^4)*(e^2))))))))))

noncomputable def scaledFormH2l : Form65 :=
    (.add (.add (.add (.add (.add (.add (.mul (.mul (.lit 84) (.mul (powHW1j (.atom 2) 4) (.atom 3))) (.mul (.mul (.atom 4) (.atom 14)) (.mul (powHW1j x0Form2j 2) (powHW1j (.atom 9) 3))))
    (.mul (.mul (.lit 72) (.mul (powHW1j (.atom 2) 4) (.atom 3))) (.mul (.mul (.atom 4) (.atom 14)) (.mul x1Form2j (powHW1j (.atom 9) 3)))))
    (.add (negHW1j (.mul (.mul (.lit 3328) (powHW1j (.atom 2) 4)) (.mul (.atom 1) (.mul (powHW1j x0Form2j 3) (powHW1j (.atom 9) 3)))))
    (.mul (.mul (.lit 3824) (.mul (powHW1j (.atom 2) 4) (.atom 1))) (.mul x0Form2j (.mul x1Form2j (powHW1j (.atom 9) 3))))))
    (.add (.add (.mul (.mul (.lit 216) (powHW1j (.atom 2) 4)) (.mul (.atom 1) (.mul x2Form2j (powHW1j (.atom 9) 3))))
    (negHW1j (.mul (.mul (.lit 48) (.mul (powHW1j (.atom 2) 4) (.atom 14))) (.mul (.atom 6) (.mul (powHW1j x0Form2j 2) (powHW1j (.atom 9) 3))))))
    (.add (negHW1j (.mul (.mul (.lit 288) (.mul (powHW1j (.atom 2) 4) (.atom 14))) (.mul (.atom 6) (.mul x1Form2j (powHW1j (.atom 9) 3)))))
    (.add (negHW1j (.mul (.mul (.lit 96) (powHW1j (.atom 2) 4)) (.mul (.atom 14) (.mul (powHW1j x0Form2j 2) (powHW1j (.atom 9) 3)))))
    (.mul (.mul (.lit 160) (powHW1j (.atom 2) 4)) (.mul (.atom 14) (.mul x1Form2j (powHW1j (.atom 9) 3))))))))
    (.add (.add (.add (negHW1j (.mul (.mul (.lit 1248) (powHW1j (.atom 2) 4)) (.mul (powHW1j x0Form2j 4) (powHW1j (.atom 9) 2))))
    (.mul (.mul (.lit 2704) (powHW1j (.atom 2) 4)) (.mul (powHW1j x0Form2j 2) (.mul x1Form2j (powHW1j (.atom 9) 2)))))
    (.add (negHW1j (.mul (.mul (.lit 752) (powHW1j (.atom 2) 4)) (.mul x0Form2j (.mul x2Form2j (powHW1j (.atom 9) 2)))))
    (.add (negHW1j (.mul (.mul (.lit 752) (powHW1j (.atom 2) 4)) (.mul (powHW1j x1Form2j 2) (powHW1j (.atom 9) 2))))
    (negHW1j (.mul (.mul (.lit 48) (powHW1j (.atom 2) 4)) (.mul x3Form2j (powHW1j (.atom 9) 2)))))))
    (.add (.add (.mul (.mul (.lit 6) (.mul (powHW1j (.atom 2) 3) (powHW1j (.atom 3) 2))) (.mul (.mul (.atom 4) (powHW1j (.atom 14) 2)) (.mul v0Form2j (powHW1j (.atom 9) 3))))
    (.mul (.mul (.lit 12) (.mul (powHW1j (.atom 2) 3) (.atom 3))) (.mul (.mul (powHW1j (.atom 14) 2) (.atom 6)) (.mul v0Form2j (powHW1j (.atom 9) 3)))))
    (.add (negHW1j (.mul (.mul (.lit 48) (.mul (powHW1j (.atom 2) 3) (.atom 3))) (.mul (powHW1j (.atom 14) 2) (.mul v0Form2j (powHW1j (.atom 9) 3)))))
    (.add (.mul (.mul (.lit 24) (.mul (powHW1j (.atom 2) 3) (.atom 3))) (.mul (.mul (.atom 14) (.atom 8)) (.mul (powHW1j x0Form2j 2) (powHW1j (.atom 9) 3))))
    (.mul (.mul (.lit 144) (.mul (powHW1j (.atom 2) 3) (.atom 3))) (.mul (.mul (.atom 14) (.atom 8)) (.mul x1Form2j (powHW1j (.atom 9) 3)))))))))
    (.add (.add (.add (.add (negHW1j (.mul (.mul (.lit 24) (.mul (powHW1j (.atom 2) 3) (.atom 3))) (.mul (.mul (.atom 14) (powHW1j x0Form2j 2)) (.mul v0Form2j (powHW1j (.atom 9) 2)))))
    (negHW1j (.mul (.mul (.lit 48) (.mul (powHW1j (.atom 2) 3) (.atom 3))) (.mul (.mul (.atom 14) x0Form2j) (.mul v1Form2j (powHW1j (.atom 9) 2))))))
    (.add (.mul (.mul (.lit 48) (.mul (powHW1j (.atom 2) 3) (.atom 3))) (.mul (.mul (.atom 14) x1Form2j) (.mul v0Form2j (powHW1j (.atom 9) 2))))
    (.add (.mul (.mul (.lit 240) (.mul (powHW1j (.atom 2) 3) (.atom 4))) (.mul (.mul (powHW1j (.atom 1) 2) (.atom 14)) (.mul (powHW1j x0Form2j 2) (powHW1j (.atom 9) 3))))
    (negHW1j (.mul (.mul (.lit 96) (.mul (powHW1j (.atom 2) 3) (.atom 4))) (.mul (.mul (.atom 1) (powHW1j (.atom 14) 2)) (.mul x0Form2j (powHW1j (.atom 9) 3))))))))
    (.add (.add (negHW1j (.mul (.mul (.mul (.lit 384) (powHW1j (.atom 2) 3)) (.mul (.atom 4) (.atom 1))) (.mul (.mul (.atom 14) x0Form2j) (.mul x1Form2j (powHW1j (.atom 9) 2)))))
    (negHW1j (.mul (.mul (.lit 240) (.mul (powHW1j (.atom 2) 3) (.atom 4))) (.mul (powHW1j x0Form2j 2) (.mul v0Form2j (powHW1j (.atom 9) 3))))))
    (.add (negHW1j (.mul (.mul (.lit 48) (.mul (powHW1j (.atom 2) 3) (.atom 4))) (.mul x0Form2j (.mul v1Form2j (powHW1j (.atom 9) 3)))))
    (.add (.mul (.mul (.lit 48) (.mul (powHW1j (.atom 2) 3) (.atom 4))) (.mul x1Form2j (.mul v0Form2j (powHW1j (.atom 9) 3))))
    (.mul (.mul (.lit 216) (.mul (powHW1j (.atom 2) 3) (.atom 1))) (.mul (.mul (.atom 14) (.atom 7)) (.mul x1Form2j (powHW1j (.atom 9) 3))))))))
    (.add (.add (.add (.mul (.mul (.lit 36) (.mul (powHW1j (.atom 2) 3) (powHW1j (.atom 14) 2))) (.mul (.atom 7) (.mul x0Form2j (powHW1j (.atom 9) 3))))
    (.mul (.mul (.lit 144) (.mul (powHW1j (.atom 2) 3) (.atom 14))) (.mul (.mul (.atom 7) x0Form2j) (.mul x1Form2j (powHW1j (.atom 9) 2)))))
    (.add (negHW1j (.mul (.mul (.lit 24) (.mul (powHW1j (.atom 2) 2) (powHW1j (.atom 3) 2))) (.mul (.mul (powHW1j (.atom 14) 2) (.atom 8)) (.mul v0Form2j (powHW1j (.atom 9) 3)))))
    (.add (.mul (.mul (.mul (.lit 6) (powHW1j (.atom 2) 2)) (.mul (.atom 3) (.atom 4))) (.mul (.mul (powHW1j (.atom 1) 2) (powHW1j (.atom 14) 2)) (.mul v0Form2j (powHW1j (.atom 9) 3))))
    (.mul (.mul (.lit 21) (.mul (powHW1j (.atom 2) 2) (.atom 3))) (.mul (.mul (.atom 4) (.atom 14)) (.mul (powHW1j v0Form2j 2) (powHW1j (.atom 9) 3)))))))
    (.add (.add (negHW1j (.mul (.mul (.mul (.lit 36) (powHW1j (.atom 2) 2)) (.mul (.atom 3) (.atom 1))) (.mul (.mul (powHW1j (.atom 14) 2) (.atom 7)) (.mul v0Form2j (powHW1j (.atom 9) 3)))))
    (.mul (.mul (.lit 18) (.mul (powHW1j (.atom 2) 2) (powHW1j (.atom 4) 2))) (.mul (.mul (.atom 1) (.atom 14)) (.mul v1Form2j (powHW1j (.atom 9) 3)))))
    (.add (negHW1j (.mul (.mul (.lit 24) (.mul (powHW1j (.atom 2) 2) (powHW1j (.atom 1) 2))) (.mul (.mul (powHW1j (.atom 14) 2) (.atom 6)) (.mul v0Form2j (powHW1j (.atom 9) 3)))))
    (.add (.mul (.mul (.lit 24) (.mul (powHW1j (.atom 2) 2) (powHW1j (.atom 1) 2))) (.mul (powHW1j (.atom 14) 2) (.mul v0Form2j (powHW1j (.atom 9) 3))))
    (negHW1j (.mul (.mul (.lit 120) (.mul (powHW1j (.atom 2) 2) (powHW1j (.atom 1) 2))) (.mul (.mul (.atom 14) (powHW1j x0Form2j 2)) (.mul v0Form2j (powHW1j (.atom 9) 2)))))))))))
    (.add (.add (.add (.add (.add (negHW1j (.mul (.mul (.lit 120) (.mul (powHW1j (.atom 2) 2) (powHW1j (.atom 1) 2))) (.mul (.mul (.atom 14) x0Form2j) (.mul v1Form2j (powHW1j (.atom 9) 2)))))
    (.mul (.mul (.lit 120) (.mul (powHW1j (.atom 2) 2) (powHW1j (.atom 1) 2))) (.mul (.mul (.atom 14) x1Form2j) (.mul v0Form2j (powHW1j (.atom 9) 2)))))
    (.add (.mul (.mul (.lit 120) (.mul (powHW1j (.atom 2) 2) (.atom 1))) (.mul (.mul (powHW1j (.atom 14) 2) x0Form2j) (.mul v0Form2j (powHW1j (.atom 9) 2))))
    (.mul (.mul (.lit 12) (.mul (powHW1j (.atom 2) 2) (.atom 1))) (.mul (powHW1j (.atom 14) 2) (.mul v1Form2j (powHW1j (.atom 9) 2))))))
    (.add (.add (.mul (.mul (.lit 168) (.mul (powHW1j (.atom 2) 2) (.atom 1))) (.mul (.mul (.atom 14) (powHW1j x0Form2j 2)) (.mul v1Form2j (.atom 9))))
    (.mul (.mul (.mul (.lit 144) (powHW1j (.atom 2) 2)) (.mul (.atom 1) (.atom 14))) (.mul (.mul x0Form2j x1Form2j) (.mul v0Form2j (.atom 9)))))
    (.add (.mul (.mul (.lit 120) (.mul (powHW1j (.atom 2) 2) (.atom 1))) (.mul (.mul (.atom 14) x0Form2j) (.mul v2Form2j (.atom 9))))
    (.add (negHW1j (.mul (.mul (.lit 120) (.mul (powHW1j (.atom 2) 2) (.atom 1))) (.mul (.mul (.atom 14) x2Form2j) (.mul v0Form2j (.atom 9)))))
    (negHW1j (.mul (.mul (.lit 544) (.mul (powHW1j (.atom 2) 2) (.atom 1))) (.mul x0Form2j (.mul (powHW1j v0Form2j 2) (powHW1j (.atom 9) 3)))))))))
    (.add (.add (.add (.mul (.mul (.lit 584) (.mul (powHW1j (.atom 2) 2) (.atom 1))) (.mul v0Form2j (.mul v1Form2j (powHW1j (.atom 9) 3))))
    (.mul (.mul (.lit 96) (.mul (powHW1j (.atom 2) 2) (powHW1j (.atom 14) 2))) (.mul (powHW1j x0Form2j 2) (.mul v0Form2j (.atom 9)))))
    (.add (.mul (.mul (.lit 24) (.mul (powHW1j (.atom 2) 2) (powHW1j (.atom 14) 2))) (.mul x0Form2j (.mul v1Form2j (.atom 9))))
    (.add (.mul (.mul (.lit 48) (.mul (powHW1j (.atom 2) 2) (powHW1j (.atom 14) 2))) (.mul x1Form2j (.mul v0Form2j (.atom 9))))
    (negHW1j (.mul (.mul (.lit 12) (powHW1j (.atom 2) 2)) (.mul (powHW1j (.atom 14) 2) (.mul v2Form2j (.atom 9))))))))
    (.add (.add (negHW1j (.mul (.mul (.lit 12) (.mul (powHW1j (.atom 2) 2) (.atom 14))) (.mul (.atom 6) (.mul (powHW1j v0Form2j 2) (powHW1j (.atom 9) 3)))))
    (negHW1j (.mul (.mul (.lit 96) (powHW1j (.atom 2) 2)) (.mul (.atom 14) (.mul (powHW1j x0Form2j 2) v2Form2j)))))
    (.add (negHW1j (.mul (.mul (.lit 96) (.mul (powHW1j (.atom 2) 2) (.atom 14))) (.mul x0Form2j (.mul x1Form2j v1Form2j))))
    (.add (.mul (.mul (.lit 96) (.mul (powHW1j (.atom 2) 2) (.atom 14))) (.mul x0Form2j (.mul x2Form2j v0Form2j)))
    (negHW1j (.mul (.mul (.lit 48) (powHW1j (.atom 2) 2)) (.mul (.atom 14) (.mul x0Form2j v3Form2j)))))))))
    (.add (.add (.add (.add (.mul (.mul (.lit 96) (powHW1j (.atom 2) 2)) (.mul (.atom 14) (.mul (powHW1j x1Form2j 2) v0Form2j)))
    (negHW1j (.mul (.mul (.lit 48) (powHW1j (.atom 2) 2)) (.mul (.atom 14) (.mul x1Form2j v2Form2j)))))
    (.add (.mul (.mul (.lit 48) (powHW1j (.atom 2) 2)) (.mul (.atom 14) (.mul x2Form2j v1Form2j)))
    (.add (.mul (.mul (.lit 48) (powHW1j (.atom 2) 2)) (.mul (.atom 14) (.mul x3Form2j v0Form2j)))
    (.mul (.mul (.lit 36) (powHW1j (.atom 2) 2)) (.mul (.atom 14) (.mul (powHW1j v0Form2j 2) (powHW1j (.atom 9) 3)))))))
    (.add (.add (negHW1j (.mul (.mul (.lit 192) (powHW1j (.atom 2) 2)) (.mul (powHW1j x0Form2j 2) (.mul (powHW1j v0Form2j 2) (powHW1j (.atom 9) 2)))))
    (.mul (.mul (.lit 616) (.mul (powHW1j (.atom 2) 2) x0Form2j)) (.mul v0Form2j (.mul v1Form2j (powHW1j (.atom 9) 2)))))
    (.add (negHW1j (.mul (.mul (.lit 36) (powHW1j (.atom 2) 2)) (.mul x1Form2j (.mul (powHW1j v0Form2j 2) (powHW1j (.atom 9) 2)))))
    (.add (negHW1j (.mul (.mul (.lit 164) (powHW1j (.atom 2) 2)) (.mul v0Form2j (.mul v2Form2j (powHW1j (.atom 9) 2)))))
    (negHW1j (.mul (.mul (.lit 140) (powHW1j (.atom 2) 2)) (.mul (powHW1j v1Form2j 2) (powHW1j (.atom 9) 2))))))))
    (.add (.add (.add (.mul (.mul (.mul (.lit 12) (.atom 2)) (.mul (.atom 3) (powHW1j (.atom 1) 2))) (.mul (.mul (powHW1j (.atom 14) 2) (.atom 8)) (.mul v0Form2j (powHW1j (.atom 9) 3))))
    (.mul (.mul (.lit 6) (.mul (.atom 2) (.atom 3))) (.mul (.mul (.atom 14) (.atom 8)) (.mul (powHW1j v0Form2j 2) (powHW1j (.atom 9) 3)))))
    (.add (negHW1j (.mul (.mul (.lit 6) (.mul (.atom 2) (.atom 3))) (.mul (.atom 14) (.mul (powHW1j v0Form2j 3) (powHW1j (.atom 9) 2)))))
    (.add (.mul (.mul (.lit 60) (.mul (.atom 2) (.atom 4))) (.mul (.mul (powHW1j (.atom 1) 2) (.atom 14)) (.mul (powHW1j v0Form2j 2) (powHW1j (.atom 9) 3))))
    (negHW1j (.mul (.mul (.mul (.lit 96) (.atom 2)) (.mul (.atom 4) (.atom 1))) (.mul (.mul (.atom 14) v0Form2j) (.mul v1Form2j (powHW1j (.atom 9) 2))))))))
    (.add (.add (negHW1j (.mul (.mul (.lit 60) (.atom 2)) (.mul (.atom 4) (.mul (powHW1j v0Form2j 3) (powHW1j (.atom 9) 3)))))
    (.mul (.mul (.lit 36) (.mul (.atom 2) (.atom 14))) (.mul (.mul (.atom 7) v0Form2j) (.mul v1Form2j (powHW1j (.atom 9) 2)))))
    (.add (negHW1j (.mul (.mul (.lit 30) (powHW1j (.atom 1) 2)) (.mul (.atom 14) (.mul (powHW1j v0Form2j 3) (powHW1j (.atom 9) 2)))))
    (.add (.mul (.mul (.lit 78) (.mul (.atom 1) (.atom 14))) (.mul (powHW1j v0Form2j 2) (.mul v1Form2j (.atom 9))))
    (.mul (.lit 30) (.mul (powHW1j v0Form2j 4) (powHW1j (.atom 9) 2))))))))))

noncomputable def thirdH2l {F : Type} [CommRing F] (a b lam w t r5 r6 r7 r8 p f j s z z1 z2 z3 w1 w2 w3 : F) : F :=
    (((((((72*((a^4)*b))*(lam*(t*p)))+
    (((720*(a^4))*(w*p))+
    ((312*(a^4))*(w*f))))+
    ((-(1152*((a^4)*w)))+
    ((-((288*(a^4))*(t*(r6*p))))+
    ((160*(a^4))*(t*p)))))+
    (((-(240*((a^4)*t)))+
    (((6*((a^3)*(b^2)))*(lam*((t^2)*s)))+
    ((12*((a^3)*b))*((t^2)*(r6*s)))))+
    ((-((48*(a^3))*(b*((t^2)*s))))+
    (((144*((a^3)*b))*(t*(r8*p)))+
    ((48*((a^3)*b))*(t*(p*z)))))))+
    (((((48*(a^3))*(b*(t*z)))+
    ((-((48*(a^3))*(b*(t*z1))))+
    (-((96*(a^3))*(lam*(w*(t^2)))))))+
    (((216*((a^3)*w))*(t*(r7*p)))+
    (((36*(a^3))*((t^2)*r7))+
    (-((24*((a^2)*(b^2)))*((t^2)*(r8*s)))))))+
    ((((6*((a^2)*b))*((lam*(w^2))*((t^2)*s)))+
    ((-((36*((a^2)*b))*((w*(t^2))*(r7*s))))+
    ((18*((a^2)*(lam^2)))*((w*t)*(p*s)))))+
    (((-((24*((a^2)*(w^2)))*((t^2)*(r6*s))))+
    ((72*(a^2))*((w^2)*((t^2)*s))))+
    (((600*((a^2)*(w^2)))*(t*(p*z)))+
    ((240*(a^2))*((w^2)*(t*z))))))))+
    ((((((168*(a^2))*((w^2)*(t*z1)))+
    ((-((216*(a^2))*((w^2)*(t*z2))))+
    (-((72*(a^2))*(w*((t^2)*z))))))+
    ((-((12*(a^2))*(w*((t^2)*z1))))+
    ((-((72*(a^2))*((t^2)*(s*w1))))+
    ((12*(a^2))*((t^2)*(s*w2))))))+
    (((-((192*((a^2)*t))*(p*(z*w1))))+
    ((-((96*(a^2))*(t*(z*w2))))+
    (-((48*(a^2))*(t*(z*w3))))))+
    (((96*(a^2))*(t*(z1*w1)))+
    ((-((48*(a^2))*(t*(z1*w2))))+
    ((48*(a^2))*(t*(z2*w1)))))))+
    (((((544*(a^2))*(p*(s*z)))+
    ((-((280*(a^2))*(p*(s*z1))))+
    (-((164*(a^2))*(f*(s*z))))))+
    ((-((864*(a^2))*(s*z)))+
    (((616*(a^2))*(s*z1))+
    (-((164*(a^2))*(s*z2))))))+
    ((((12*(a*b))*(((w^2)*(t^2))*(r8*s)))+
    ((-(((96*a)*(lam*w))*((t*p)*(s*z))))+
    (-((96*(a*lam))*((w*t)*(s*z1))))))+
    ((((36*(a*t))*((r7*p)*(s*z)))+
    ((36*(a*t))*(r7*(s*z1))))+
    (((78*(w*t))*(p*(s*(z^2))))+
    ((156*(w*t))*(s*(z*z1)))))))))

noncomputable def thirdFormH2l : Form65 :=
    (.add (.add (.add (.add (.add (.mul (.mul (.lit 72) (.mul (powHW1j (.atom 2) 4) (.atom 3))) (.mul (.atom 4) (.mul (.atom 14) (.atom 10))))
    (.add (.mul (.mul (.lit 720) (powHW1j (.atom 2) 4)) (.mul (.atom 1) (.atom 10)))
    (.mul (.mul (.lit 312) (powHW1j (.atom 2) 4)) (.mul (.atom 1) (.atom 11)))))
    (.add (negHW1j (.mul (.lit 1152) (.mul (powHW1j (.atom 2) 4) (.atom 1))))
    (.add (negHW1j (.mul (.mul (.lit 288) (powHW1j (.atom 2) 4)) (.mul (.atom 14) (.mul (.atom 6) (.atom 10)))))
    (.mul (.mul (.lit 160) (powHW1j (.atom 2) 4)) (.mul (.atom 14) (.atom 10))))))
    (.add (.add (negHW1j (.mul (.lit 240) (.mul (powHW1j (.atom 2) 4) (.atom 14))))
    (.add (.mul (.mul (.lit 6) (.mul (powHW1j (.atom 2) 3) (powHW1j (.atom 3) 2))) (.mul (.atom 4) (.mul (powHW1j (.atom 14) 2) signForm2j)))
    (.mul (.mul (.lit 12) (.mul (powHW1j (.atom 2) 3) (.atom 3))) (.mul (powHW1j (.atom 14) 2) (.mul (.atom 6) signForm2j)))))
    (.add (negHW1j (.mul (.mul (.lit 48) (powHW1j (.atom 2) 3)) (.mul (.atom 3) (.mul (powHW1j (.atom 14) 2) signForm2j))))
    (.add (.mul (.mul (.lit 144) (.mul (powHW1j (.atom 2) 3) (.atom 3))) (.mul (.atom 14) (.mul (.atom 8) (.atom 10))))
    (.mul (.mul (.lit 48) (.mul (powHW1j (.atom 2) 3) (.atom 3))) (.mul (.atom 14) (.mul (.atom 10) (.atom 15))))))))
    (.add (.add (.add (.mul (.mul (.lit 48) (powHW1j (.atom 2) 3)) (.mul (.atom 3) (.mul (.atom 14) (.atom 15))))
    (.add (negHW1j (.mul (.mul (.lit 48) (powHW1j (.atom 2) 3)) (.mul (.atom 3) (.mul (.atom 14) (.atom 16)))))
    (negHW1j (.mul (.mul (.lit 96) (powHW1j (.atom 2) 3)) (.mul (.atom 4) (.mul (.atom 1) (powHW1j (.atom 14) 2)))))))
    (.add (.mul (.mul (.lit 216) (.mul (powHW1j (.atom 2) 3) (.atom 1))) (.mul (.atom 14) (.mul (.atom 7) (.atom 10))))
    (.add (.mul (.mul (.lit 36) (powHW1j (.atom 2) 3)) (.mul (powHW1j (.atom 14) 2) (.atom 7)))
    (negHW1j (.mul (.mul (.lit 24) (.mul (powHW1j (.atom 2) 2) (powHW1j (.atom 3) 2))) (.mul (powHW1j (.atom 14) 2) (.mul (.atom 8) signForm2j)))))))
    (.add (.add (.mul (.mul (.lit 6) (.mul (powHW1j (.atom 2) 2) (.atom 3))) (.mul (.mul (.atom 4) (powHW1j (.atom 1) 2)) (.mul (powHW1j (.atom 14) 2) signForm2j)))
    (.add (negHW1j (.mul (.mul (.lit 36) (.mul (powHW1j (.atom 2) 2) (.atom 3))) (.mul (.mul (.atom 1) (powHW1j (.atom 14) 2)) (.mul (.atom 7) signForm2j))))
    (.mul (.mul (.lit 18) (.mul (powHW1j (.atom 2) 2) (powHW1j (.atom 4) 2))) (.mul (.mul (.atom 1) (.atom 14)) (.mul (.atom 10) signForm2j)))))
    (.add (.add (negHW1j (.mul (.mul (.lit 24) (.mul (powHW1j (.atom 2) 2) (powHW1j (.atom 1) 2))) (.mul (powHW1j (.atom 14) 2) (.mul (.atom 6) signForm2j))))
    (.mul (.mul (.lit 72) (powHW1j (.atom 2) 2)) (.mul (powHW1j (.atom 1) 2) (.mul (powHW1j (.atom 14) 2) signForm2j))))
    (.add (.mul (.mul (.lit 600) (.mul (powHW1j (.atom 2) 2) (powHW1j (.atom 1) 2))) (.mul (.atom 14) (.mul (.atom 10) (.atom 15))))
    (.mul (.mul (.lit 240) (powHW1j (.atom 2) 2)) (.mul (powHW1j (.atom 1) 2) (.mul (.atom 14) (.atom 15)))))))))
    (.add (.add (.add (.add (.mul (.mul (.lit 168) (powHW1j (.atom 2) 2)) (.mul (powHW1j (.atom 1) 2) (.mul (.atom 14) (.atom 16))))
    (.add (negHW1j (.mul (.mul (.lit 216) (powHW1j (.atom 2) 2)) (.mul (powHW1j (.atom 1) 2) (.mul (.atom 14) (.atom 17)))))
    (negHW1j (.mul (.mul (.lit 72) (powHW1j (.atom 2) 2)) (.mul (.atom 1) (.mul (powHW1j (.atom 14) 2) (.atom 15)))))))
    (.add (negHW1j (.mul (.mul (.lit 12) (powHW1j (.atom 2) 2)) (.mul (.atom 1) (.mul (powHW1j (.atom 14) 2) (.atom 16)))))
    (.add (negHW1j (.mul (.mul (.lit 72) (powHW1j (.atom 2) 2)) (.mul (powHW1j (.atom 14) 2) (.mul signForm2j (.atom 19)))))
    (.mul (.mul (.lit 12) (powHW1j (.atom 2) 2)) (.mul (powHW1j (.atom 14) 2) (.mul signForm2j (.atom 20)))))))
    (.add (.add (negHW1j (.mul (.mul (.lit 192) (.mul (powHW1j (.atom 2) 2) (.atom 14))) (.mul (.atom 10) (.mul (.atom 15) (.atom 19)))))
    (.add (negHW1j (.mul (.mul (.lit 96) (powHW1j (.atom 2) 2)) (.mul (.atom 14) (.mul (.atom 15) (.atom 20)))))
    (negHW1j (.mul (.mul (.lit 48) (powHW1j (.atom 2) 2)) (.mul (.atom 14) (.mul (.atom 15) (.atom 21)))))))
    (.add (.mul (.mul (.lit 96) (powHW1j (.atom 2) 2)) (.mul (.atom 14) (.mul (.atom 16) (.atom 19))))
    (.add (negHW1j (.mul (.mul (.lit 48) (powHW1j (.atom 2) 2)) (.mul (.atom 14) (.mul (.atom 16) (.atom 20)))))
    (.mul (.mul (.lit 48) (powHW1j (.atom 2) 2)) (.mul (.atom 14) (.mul (.atom 17) (.atom 19))))))))
    (.add (.add (.add (.mul (.mul (.lit 544) (powHW1j (.atom 2) 2)) (.mul (.atom 10) (.mul signForm2j (.atom 15))))
    (.add (negHW1j (.mul (.mul (.lit 280) (powHW1j (.atom 2) 2)) (.mul (.atom 10) (.mul signForm2j (.atom 16)))))
    (negHW1j (.mul (.mul (.lit 164) (powHW1j (.atom 2) 2)) (.mul (.atom 11) (.mul signForm2j (.atom 15)))))))
    (.add (negHW1j (.mul (.mul (.lit 864) (powHW1j (.atom 2) 2)) (.mul signForm2j (.atom 15))))
    (.add (.mul (.mul (.lit 616) (powHW1j (.atom 2) 2)) (.mul signForm2j (.atom 16)))
    (negHW1j (.mul (.mul (.lit 164) (powHW1j (.atom 2) 2)) (.mul signForm2j (.atom 17)))))))
    (.add (.add (.mul (.mul (.lit 12) (.mul (.atom 2) (.atom 3))) (.mul (.mul (powHW1j (.atom 1) 2) (powHW1j (.atom 14) 2)) (.mul (.atom 8) signForm2j)))
    (.add (negHW1j (.mul (.mul (.mul (.lit 96) (.atom 2)) (.mul (.atom 4) (.atom 1))) (.mul (.mul (.atom 14) (.atom 10)) (.mul signForm2j (.atom 15)))))
    (negHW1j (.mul (.mul (.lit 96) (.mul (.atom 2) (.atom 4))) (.mul (.mul (.atom 1) (.atom 14)) (.mul signForm2j (.atom 16)))))))
    (.add (.add (.mul (.mul (.lit 36) (.mul (.atom 2) (.atom 14))) (.mul (.mul (.atom 7) (.atom 10)) (.mul signForm2j (.atom 15))))
    (.mul (.mul (.lit 36) (.mul (.atom 2) (.atom 14))) (.mul (.atom 7) (.mul signForm2j (.atom 16)))))
    (.add (.mul (.mul (.lit 78) (.mul (.atom 1) (.atom 14))) (.mul (.atom 10) (.mul signForm2j (powHW1j (.atom 15) 2))))
    (.mul (.mul (.lit 156) (.mul (.atom 1) (.atom 14))) (.mul signForm2j (.mul (.atom 15) (.atom 16))))))))))

noncomputable def gapH2l : Form65 :=
  subHW1j scaledFormH2l (.mul (.atom 9) (.add (.mul (.lit 2) (.add firstFormH2j (.mul (.atom 9) forceFormH2j))) (.mul (powHW1j (.atom 9) 2) thirdFormH2l)))

end QSR.Integration.Ord.AxisField.Lower
