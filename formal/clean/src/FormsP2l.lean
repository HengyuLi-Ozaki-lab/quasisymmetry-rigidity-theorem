import Integral2k
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 650000000
set_option maxRecDepth 190000
attribute [local instance] czW1f

noncomputable def unscaledP2l {F : Type} [Field F] (a b lam w t r5 r6 r7 r8 x p f j y v g i : F) : F :=
    (((((((2*(a^3))*((b^2)*(lam*(t^2))))+
    ((4*(a^3))*(b*((t^2)*r6))))+
    ((-((16*(a^3))*(b*(t^2))))+
    ((8*(a^3))*(b*(t*(x^2))))))+
    (((-((16*(a^3))*(lam*(x^2))))+
    (-((8*(a^2))*((b^2)*((t^2)*r8)))))+
    (((2*((a^2)*b))*(lam*((w^2)*(t^2))))+
    (((4*((a^2)*b))*(lam*(t*y)))+
    (-((12*((a^2)*b))*(w*((t^2)*r7))))))))+
    ((((-((4*((a^2)*(lam^2)))*(w*(t*x))))+
    (-((8*(a^2))*((w^2)*((t^2)*r6)))))+
    (((8*(a^2))*((w^2)*(t^2)))+
    (((24*(a^2))*(w*((t^2)*x)))+
    ((16*(a^2))*(w*(t*(x^3)))))))+
    ((((16*((a^2)*w))*(t*(x*p)))+
    (-((96*(a^2))*(w*(x*y)))))+
    (((28*(a^2))*(w*v))+
    (((8*(a^2))*((t^2)*p))+
    (-((16*(a^2))*(t*(r6*y)))))))))+
    (((((-((64*(a^2))*(t*((x^2)*p))))+
    ((32*(a^2))*(t*(x*f))))+
    (((32*(a^2))*(t*(p^2)))+
    ((24*(a^2))*(t*y))))+
    (((-((40*(a^2))*((x^2)*y)))+
    ((56*(a^2))*(x*v)))+
    (((8*(a^2))*(p*y))+
    ((-(8*((a^2)*g)))+
    ((4*(a*b))*((w^2)*((t^2)*r8)))))))+
    (((((8*(a*b))*(t*(r8*y)))+
    ((2*a)*(b*(t*(y^2)))))+
    ((-((4*a)*(lam*(y^2))))+
    (((12*(a*w))*(t*(r7*y)))+
    ((4*w)*(t*(x*(y^2)))))))+
    ((((4*w)*(t*(y*v)))+
    (-((16*t)*(x*(y*v)))))+
    (((8*t)*(y*g))+
    ((8*(t*(v^2)))+
    (6*(y^3))))))))

noncomputable def scaledP2l {F : Type} [Field F] (a b lam w t r5 r6 r7 r8 x P N J y v g i e : F) : F :=
    (((((((2*((a^3)*(b^2)))*(lam*((t^2)*(e^3))))+
    ((4*((a^3)*b))*((t^2)*(r6*(e^3)))))+
    ((-((16*(a^3))*(b*((t^2)*(e^3)))))+
    ((8*((a^3)*b))*(t*((x^2)*(e^2))))))+
    (((-((16*(a^3))*(lam*((x^2)*(e^3)))))+
    (-((8*((a^2)*(b^2)))*((t^2)*(r8*(e^3))))))+
    (((2*((a^2)*b))*((lam*(w^2))*((t^2)*(e^3))))+
    (((4*((a^2)*b))*((lam*t)*(y*(e^3))))+
    (-((12*((a^2)*b))*((w*(t^2))*(r7*(e^3)))))))))+
    ((((-((4*((a^2)*(lam^2)))*((w*t)*(x*(e^3)))))+
    (-((8*((a^2)*(w^2)))*((t^2)*(r6*(e^3))))))+
    (((8*(a^2))*((w^2)*((t^2)*(e^3))))+
    (((24*((a^2)*w))*((t^2)*(x*(e^2))))+
    ((16*((a^2)*w))*(t*((x^3)*e))))))+
    ((((16*((a^2)*w))*((t*x)*(P*e)))+
    (-((96*((a^2)*w))*(x*(y*(e^3))))))+
    (((28*(a^2))*(w*(v*(e^3))))+
    (((8*(a^2))*((t^2)*(P*e)))+
    (-((16*((a^2)*t))*(r6*(y*(e^3))))))))))+
    (((((-((64*(a^2))*(t*((x^2)*P))))+
    ((32*(a^2))*(t*(x*N))))+
    (((32*(a^2))*(t*(P^2)))+
    ((24*(a^2))*(t*(y*(e^3))))))+
    (((-((40*(a^2))*((x^2)*(y*(e^2)))))+
    ((56*(a^2))*(x*(v*(e^2)))))+
    (((8*(a^2))*(P*(y*(e^2))))+
    ((-((8*(a^2))*(g*(e^2))))+
    ((4*(a*b))*(((w^2)*(t^2))*(r8*(e^3))))))))+
    (((((8*(a*b))*((t*r8)*(y*(e^3))))+
    ((2*(a*b))*(t*((y^2)*(e^2)))))+
    ((-((4*a)*(lam*((y^2)*(e^3)))))+
    (((12*(a*w))*((t*r7)*(y*(e^3))))+
    ((4*(w*t))*(x*((y^2)*e))))))+
    ((((4*(w*t))*(y*(v*e)))+
    (-((16*t)*(x*(y*v)))))+
    (((8*t)*(y*g))+
    ((8*(t*(v^2)))+
    (6*((y^3)*(e^2)))))))))

noncomputable def scaledFormP2l : Form65 :=
    (.add (.add (.add (.add (.add (.mul (.mul (.lit 2) (.mul (powHW1j (.atom 2) 3) (powHW1j (.atom 3) 2))) (.mul (.atom 4) (.mul (powHW1j (.atom 14) 2) (powHW1j (.atom 9) 3))))
    (.mul (.mul (.lit 4) (.mul (powHW1j (.atom 2) 3) (.atom 3))) (.mul (powHW1j (.atom 14) 2) (.mul (.atom 6) (powHW1j (.atom 9) 3)))))
    (.add (negHW1j (.mul (.mul (.lit 16) (powHW1j (.atom 2) 3)) (.mul (.atom 3) (.mul (powHW1j (.atom 14) 2) (powHW1j (.atom 9) 3)))))
    (.mul (.mul (.lit 8) (.mul (powHW1j (.atom 2) 3) (.atom 3))) (.mul (.atom 14) (.mul (powHW1j x0Form2j 2) (powHW1j (.atom 9) 2))))))
    (.add (.add (negHW1j (.mul (.mul (.lit 16) (powHW1j (.atom 2) 3)) (.mul (.atom 4) (.mul (powHW1j x0Form2j 2) (powHW1j (.atom 9) 3)))))
    (negHW1j (.mul (.mul (.lit 8) (.mul (powHW1j (.atom 2) 2) (powHW1j (.atom 3) 2))) (.mul (powHW1j (.atom 14) 2) (.mul (.atom 8) (powHW1j (.atom 9) 3))))))
    (.add (.mul (.mul (.lit 2) (.mul (powHW1j (.atom 2) 2) (.atom 3))) (.mul (.mul (.atom 4) (powHW1j (.atom 1) 2)) (.mul (powHW1j (.atom 14) 2) (powHW1j (.atom 9) 3))))
    (.add (.mul (.mul (.lit 4) (.mul (powHW1j (.atom 2) 2) (.atom 3))) (.mul (.mul (.atom 4) (.atom 14)) (.mul v0Form2j (powHW1j (.atom 9) 3))))
    (negHW1j (.mul (.mul (.lit 12) (.mul (powHW1j (.atom 2) 2) (.atom 3))) (.mul (.mul (.atom 1) (powHW1j (.atom 14) 2)) (.mul (.atom 7) (powHW1j (.atom 9) 3)))))))))
    (.add (.add (.add (negHW1j (.mul (.mul (.lit 4) (.mul (powHW1j (.atom 2) 2) (powHW1j (.atom 4) 2))) (.mul (.mul (.atom 1) (.atom 14)) (.mul x0Form2j (powHW1j (.atom 9) 3)))))
    (negHW1j (.mul (.mul (.lit 8) (.mul (powHW1j (.atom 2) 2) (powHW1j (.atom 1) 2))) (.mul (powHW1j (.atom 14) 2) (.mul (.atom 6) (powHW1j (.atom 9) 3))))))
    (.add (.mul (.mul (.lit 8) (powHW1j (.atom 2) 2)) (.mul (powHW1j (.atom 1) 2) (.mul (powHW1j (.atom 14) 2) (powHW1j (.atom 9) 3))))
    (.add (.mul (.mul (.lit 24) (.mul (powHW1j (.atom 2) 2) (.atom 1))) (.mul (powHW1j (.atom 14) 2) (.mul x0Form2j (powHW1j (.atom 9) 2))))
    (.mul (.mul (.lit 16) (.mul (powHW1j (.atom 2) 2) (.atom 1))) (.mul (.atom 14) (.mul (powHW1j x0Form2j 3) (.atom 9)))))))
    (.add (.add (.mul (.mul (.lit 16) (.mul (powHW1j (.atom 2) 2) (.atom 1))) (.mul (.mul (.atom 14) x0Form2j) (.mul x1Form2j (.atom 9))))
    (negHW1j (.mul (.mul (.lit 96) (.mul (powHW1j (.atom 2) 2) (.atom 1))) (.mul x0Form2j (.mul v0Form2j (powHW1j (.atom 9) 3))))))
    (.add (.mul (.mul (.lit 28) (powHW1j (.atom 2) 2)) (.mul (.atom 1) (.mul v1Form2j (powHW1j (.atom 9) 3))))
    (.add (.mul (.mul (.lit 8) (powHW1j (.atom 2) 2)) (.mul (powHW1j (.atom 14) 2) (.mul x1Form2j (.atom 9))))
    (negHW1j (.mul (.mul (.lit 16) (.mul (powHW1j (.atom 2) 2) (.atom 14))) (.mul (.atom 6) (.mul v0Form2j (powHW1j (.atom 9) 3))))))))))
    (.add (.add (.add (.add (negHW1j (.mul (.mul (.lit 64) (powHW1j (.atom 2) 2)) (.mul (.atom 14) (.mul (powHW1j x0Form2j 2) x1Form2j))))
    (.mul (.mul (.lit 32) (powHW1j (.atom 2) 2)) (.mul (.atom 14) (.mul x0Form2j x2Form2j))))
    (.add (.mul (.mul (.lit 32) (powHW1j (.atom 2) 2)) (.mul (.atom 14) (powHW1j x1Form2j 2)))
    (.mul (.mul (.lit 24) (powHW1j (.atom 2) 2)) (.mul (.atom 14) (.mul v0Form2j (powHW1j (.atom 9) 3))))))
    (.add (.add (negHW1j (.mul (.mul (.lit 40) (powHW1j (.atom 2) 2)) (.mul (powHW1j x0Form2j 2) (.mul v0Form2j (powHW1j (.atom 9) 2)))))
    (.mul (.mul (.lit 56) (powHW1j (.atom 2) 2)) (.mul x0Form2j (.mul v1Form2j (powHW1j (.atom 9) 2)))))
    (.add (.mul (.mul (.lit 8) (powHW1j (.atom 2) 2)) (.mul x1Form2j (.mul v0Form2j (powHW1j (.atom 9) 2))))
    (.add (negHW1j (.mul (.mul (.lit 8) (powHW1j (.atom 2) 2)) (.mul v2Form2j (powHW1j (.atom 9) 2))))
    (.mul (.mul (.lit 4) (.mul (.atom 2) (.atom 3))) (.mul (.mul (powHW1j (.atom 1) 2) (powHW1j (.atom 14) 2)) (.mul (.atom 8) (powHW1j (.atom 9) 3))))))))
    (.add (.add (.add (.mul (.mul (.lit 8) (.mul (.atom 2) (.atom 3))) (.mul (.mul (.atom 14) (.atom 8)) (.mul v0Form2j (powHW1j (.atom 9) 3))))
    (.mul (.mul (.lit 2) (.mul (.atom 2) (.atom 3))) (.mul (.atom 14) (.mul (powHW1j v0Form2j 2) (powHW1j (.atom 9) 2)))))
    (.add (negHW1j (.mul (.mul (.lit 4) (.atom 2)) (.mul (.atom 4) (.mul (powHW1j v0Form2j 2) (powHW1j (.atom 9) 3)))))
    (.add (.mul (.mul (.lit 12) (.mul (.atom 2) (.atom 1))) (.mul (.mul (.atom 14) (.atom 7)) (.mul v0Form2j (powHW1j (.atom 9) 3))))
    (.mul (.mul (.lit 4) (.mul (.atom 1) (.atom 14))) (.mul x0Form2j (.mul (powHW1j v0Form2j 2) (.atom 9)))))))
    (.add (.add (.mul (.mul (.lit 4) (.mul (.atom 1) (.atom 14))) (.mul v0Form2j (.mul v1Form2j (.atom 9))))
    (negHW1j (.mul (.mul (.lit 16) (.atom 14)) (.mul x0Form2j (.mul v0Form2j v1Form2j)))))
    (.add (.mul (.mul (.lit 8) (.atom 14)) (.mul v0Form2j v2Form2j))
    (.add (.mul (.lit 8) (.mul (.atom 14) (powHW1j v1Form2j 2)))
    (.mul (.lit 6) (.mul (powHW1j v0Form2j 3) (powHW1j (.atom 9) 2)))))))))

noncomputable def thirdP2l {F : Type} [CommRing F] (a b lam w t r5 r6 r7 r8 p f j s z z1 z2 z3 w1 w2 w3 : F) : F :=
    ((((((2*(a^3))*((b^2)*(lam*(t^2))))+
    (((4*(a^3))*(b*((t^2)*r6)))+
    (-((16*(a^3))*(b*(t^2))))))+
    (((-((8*(a^2))*((b^2)*((t^2)*r8))))+
    ((2*((a^2)*b))*(lam*((w^2)*(t^2)))))+
    (((4*((a^2)*b))*(lam*(t*s)))+
    (-((12*((a^2)*b))*(w*((t^2)*r7)))))))+
    ((((-((4*(a^2))*((lam^2)*(w*t))))+
    (-((8*(a^2))*((w^2)*((t^2)*r6)))))+
    ((-((16*(a^2))*((w^2)*(t^2))))+
    (-((36*(a^2))*(w*(p*s))))))+
    ((((96*(a^2))*(w*s))+
    (-((8*(a^2))*((t^2)*w1))))+
    ((-((16*(a^2))*(t*(r6*s))))+
    ((24*(a^2))*(t*s))))))+
    (((((8*(a^2))*(p*z))+
    ((-(112*((a^2)*z)))+
    (56*((a^2)*z1))))+
    (((-(8*((a^2)*z2)))+
    ((4*(a*b))*((w^2)*((t^2)*r8))))+
    (((8*(a*b))*(t*(r8*s)))+
    ((4*(a*b))*(t*(s*z))))))+
    (((((12*(a*w))*(t*(r7*s)))+
    (-((16*(w^2))*(t*(s*z)))))+
    ((-((20*(w^2))*(t*(s*z1))))+
    ((4*w)*(t*(z^2)))))+
    ((((20*w)*(t*(z*z1)))+
    ((16*t)*(s*(z*w1))))+
    ((-((8*t)*(s*(z*w2))))+
    (-((16*t)*(s*(z1*w1)))))))))

noncomputable def thirdFormP2l : Form65 :=
    (.add (.add (.add (.add (.mul (.mul (.lit 2) (powHW1j (.atom 2) 3)) (.mul (powHW1j (.atom 3) 2) (.mul (.atom 4) (powHW1j (.atom 14) 2))))
    (.add (.mul (.mul (.lit 4) (powHW1j (.atom 2) 3)) (.mul (.atom 3) (.mul (powHW1j (.atom 14) 2) (.atom 6))))
    (negHW1j (.mul (.mul (.lit 16) (powHW1j (.atom 2) 3)) (.mul (.atom 3) (powHW1j (.atom 14) 2))))))
    (.add (.add (negHW1j (.mul (.mul (.lit 8) (powHW1j (.atom 2) 2)) (.mul (powHW1j (.atom 3) 2) (.mul (powHW1j (.atom 14) 2) (.atom 8)))))
    (.mul (.mul (.lit 2) (.mul (powHW1j (.atom 2) 2) (.atom 3))) (.mul (.atom 4) (.mul (powHW1j (.atom 1) 2) (powHW1j (.atom 14) 2)))))
    (.add (.mul (.mul (.lit 4) (.mul (powHW1j (.atom 2) 2) (.atom 3))) (.mul (.atom 4) (.mul (.atom 14) signForm2j)))
    (negHW1j (.mul (.mul (.lit 12) (.mul (powHW1j (.atom 2) 2) (.atom 3))) (.mul (.atom 1) (.mul (powHW1j (.atom 14) 2) (.atom 7))))))))
    (.add (.add (.add (negHW1j (.mul (.mul (.lit 4) (powHW1j (.atom 2) 2)) (.mul (powHW1j (.atom 4) 2) (.mul (.atom 1) (.atom 14)))))
    (negHW1j (.mul (.mul (.lit 8) (powHW1j (.atom 2) 2)) (.mul (powHW1j (.atom 1) 2) (.mul (powHW1j (.atom 14) 2) (.atom 6))))))
    (.add (negHW1j (.mul (.mul (.lit 16) (powHW1j (.atom 2) 2)) (.mul (powHW1j (.atom 1) 2) (powHW1j (.atom 14) 2))))
    (negHW1j (.mul (.mul (.lit 36) (powHW1j (.atom 2) 2)) (.mul (.atom 1) (.mul (.atom 10) signForm2j))))))
    (.add (.add (.mul (.mul (.lit 96) (powHW1j (.atom 2) 2)) (.mul (.atom 1) signForm2j))
    (negHW1j (.mul (.mul (.lit 8) (powHW1j (.atom 2) 2)) (.mul (powHW1j (.atom 14) 2) (.atom 19)))))
    (.add (negHW1j (.mul (.mul (.lit 16) (powHW1j (.atom 2) 2)) (.mul (.atom 14) (.mul (.atom 6) signForm2j))))
    (.mul (.mul (.lit 24) (powHW1j (.atom 2) 2)) (.mul (.atom 14) signForm2j))))))
    (.add (.add (.add (.mul (.mul (.lit 8) (powHW1j (.atom 2) 2)) (.mul (.atom 10) (.atom 15)))
    (.add (negHW1j (.mul (.lit 112) (.mul (powHW1j (.atom 2) 2) (.atom 15))))
    (.mul (.lit 56) (.mul (powHW1j (.atom 2) 2) (.atom 16)))))
    (.add (.add (negHW1j (.mul (.lit 8) (.mul (powHW1j (.atom 2) 2) (.atom 17))))
    (.mul (.mul (.lit 4) (.mul (.atom 2) (.atom 3))) (.mul (powHW1j (.atom 1) 2) (.mul (powHW1j (.atom 14) 2) (.atom 8)))))
    (.add (.mul (.mul (.lit 8) (.mul (.atom 2) (.atom 3))) (.mul (.atom 14) (.mul (.atom 8) signForm2j)))
    (.mul (.mul (.lit 4) (.mul (.atom 2) (.atom 3))) (.mul (.atom 14) (.mul signForm2j (.atom 15)))))))
    (.add (.add (.add (.mul (.mul (.lit 12) (.mul (.atom 2) (.atom 1))) (.mul (.atom 14) (.mul (.atom 7) signForm2j)))
    (negHW1j (.mul (.mul (.lit 16) (powHW1j (.atom 1) 2)) (.mul (.atom 14) (.mul signForm2j (.atom 15))))))
    (.add (negHW1j (.mul (.mul (.lit 20) (powHW1j (.atom 1) 2)) (.mul (.atom 14) (.mul signForm2j (.atom 16)))))
    (.mul (.mul (.lit 4) (.atom 1)) (.mul (.atom 14) (powHW1j (.atom 15) 2)))))
    (.add (.add (.mul (.mul (.lit 20) (.atom 1)) (.mul (.atom 14) (.mul (.atom 15) (.atom 16))))
    (.mul (.mul (.lit 16) (.atom 14)) (.mul signForm2j (.mul (.atom 15) (.atom 19)))))
    (.add (negHW1j (.mul (.mul (.lit 8) (.atom 14)) (.mul signForm2j (.mul (.atom 15) (.atom 20)))))
    (negHW1j (.mul (.mul (.lit 16) (.atom 14)) (.mul signForm2j (.mul (.atom 16) (.atom 19))))))))))

noncomputable def gapP2l : Form65 :=
  subHW1j scaledFormP2l (.mul (.atom 9) (.add (.mul (.lit 2) (.add firstFormP2j (.mul (.atom 9) forceFormP2j))) (.mul (powHW1j (.atom 9) 2) thirdFormP2l)))

end QSR.Integration.Ord.AxisField.Lower
