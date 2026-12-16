import Slots2j
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 650000000
set_option maxRecDepth 190000
attribute [local instance] czW1f

noncomputable def unscaledP2j {F : Type} [Field F] (a b lam w t r5 r6 r7 r8 x p f j y v g i : F) : F :=
    ((((((4*(a^3))*(b*(t*(x^2))))+
    ((12*(a^2))*(w*((t^2)*x))))+
    (((8*(a^2))*(w*(t*(x^3))))+
    ((8*((a^2)*w))*(t*(x*p)))))+
    ((((4*(a^2))*((t^2)*p))+
    (-((32*(a^2))*(t*((x^2)*p)))))+
    (((16*(a^2))*(t*(x*f)))+
    (((16*(a^2))*(t*(p^2)))+
    (-((20*(a^2))*((x^2)*y)))))))+
    (((((28*(a^2))*(x*v))+
    ((4*(a^2))*(p*y)))+
    ((-(4*((a^2)*g)))+
    (((1*a)*(b*(t*(y^2))))+
    ((2*w)*(t*(x*(y^2)))))))+
    ((((2*w)*(t*(y*v)))+
    (-((8*t)*(x*(y*v)))))+
    (((4*t)*(y*g))+
    ((4*(t*(v^2)))+
    (3*(y^3)))))))

noncomputable def scaledP2j {F : Type} [Field F] (a b lam w t r5 r6 r7 r8 x P N J y v g i e : F) : F :=
    ((((((4*((a^3)*b))*(t*((x^2)*(e^2))))+
    ((12*((a^2)*w))*((t^2)*(x*(e^2)))))+
    (((8*((a^2)*w))*(t*((x^3)*e)))+
    ((8*((a^2)*w))*((t*x)*(P*e)))))+
    ((((4*(a^2))*((t^2)*(P*e)))+
    (-((32*(a^2))*(t*((x^2)*P)))))+
    (((16*(a^2))*(t*(x*N)))+
    (((16*(a^2))*(t*(P^2)))+
    (-((20*(a^2))*((x^2)*(y*(e^2)))))))))+
    (((((28*(a^2))*(x*(v*(e^2))))+
    ((4*(a^2))*(P*(y*(e^2)))))+
    ((-((4*(a^2))*(g*(e^2))))+
    (((1*(a*b))*(t*((y^2)*(e^2))))+
    ((2*(w*t))*(x*((y^2)*e))))))+
    ((((2*(w*t))*(y*(v*e)))+
    (-((8*t)*(x*(y*v)))))+
    (((4*t)*(y*g))+
    ((4*(t*(v^2)))+
    (3*((y^3)*(e^2))))))))

noncomputable def scaledFormP2j : Form65 :=
    (.add (.add (.add (.add (.mul (.mul (.lit 4) (.mul (powHW1j (.atom 2) 3) (.atom 3))) (.mul (.atom 14) (.mul (powHW1j x0Form2j 2) (powHW1j (.atom 9) 2))))
    (.mul (.mul (.lit 12) (.mul (powHW1j (.atom 2) 2) (.atom 1))) (.mul (powHW1j (.atom 14) 2) (.mul x0Form2j (powHW1j (.atom 9) 2)))))
    (.add (.mul (.mul (.lit 8) (.mul (powHW1j (.atom 2) 2) (.atom 1))) (.mul (.atom 14) (.mul (powHW1j x0Form2j 3) (.atom 9))))
    (.mul (.mul (.lit 8) (.mul (powHW1j (.atom 2) 2) (.atom 1))) (.mul (.mul (.atom 14) x0Form2j) (.mul x1Form2j (.atom 9))))))
    (.add (.add (.mul (.mul (.lit 4) (powHW1j (.atom 2) 2)) (.mul (powHW1j (.atom 14) 2) (.mul x1Form2j (.atom 9))))
    (negHW1j (.mul (.mul (.lit 32) (powHW1j (.atom 2) 2)) (.mul (.atom 14) (.mul (powHW1j x0Form2j 2) x1Form2j)))))
    (.add (.mul (.mul (.lit 16) (powHW1j (.atom 2) 2)) (.mul (.atom 14) (.mul x0Form2j x2Form2j)))
    (.add (.mul (.mul (.lit 16) (powHW1j (.atom 2) 2)) (.mul (.atom 14) (powHW1j x1Form2j 2)))
    (negHW1j (.mul (.mul (.lit 20) (powHW1j (.atom 2) 2)) (.mul (powHW1j x0Form2j 2) (.mul v0Form2j (powHW1j (.atom 9) 2)))))))))
    (.add (.add (.add (.mul (.mul (.lit 28) (powHW1j (.atom 2) 2)) (.mul x0Form2j (.mul v1Form2j (powHW1j (.atom 9) 2))))
    (.mul (.mul (.lit 4) (powHW1j (.atom 2) 2)) (.mul x1Form2j (.mul v0Form2j (powHW1j (.atom 9) 2)))))
    (.add (negHW1j (.mul (.mul (.lit 4) (powHW1j (.atom 2) 2)) (.mul v2Form2j (powHW1j (.atom 9) 2))))
    (.add (.mul (.mul (.lit 1) (.mul (.atom 2) (.atom 3))) (.mul (.atom 14) (.mul (powHW1j v0Form2j 2) (powHW1j (.atom 9) 2))))
    (.mul (.mul (.lit 2) (.mul (.atom 1) (.atom 14))) (.mul x0Form2j (.mul (powHW1j v0Form2j 2) (.atom 9)))))))
    (.add (.add (.mul (.mul (.lit 2) (.mul (.atom 1) (.atom 14))) (.mul v0Form2j (.mul v1Form2j (.atom 9))))
    (negHW1j (.mul (.mul (.lit 8) (.atom 14)) (.mul x0Form2j (.mul v0Form2j v1Form2j)))))
    (.add (.mul (.mul (.lit 4) (.atom 14)) (.mul v0Form2j v2Form2j))
    (.add (.mul (.lit 4) (.mul (.atom 14) (powHW1j v1Form2j 2)))
    (.mul (.lit 3) (.mul (powHW1j v0Form2j 3) (powHW1j (.atom 9) 2))))))))

noncomputable def firstP2j {F : Type} [Field F] (a b lam w t r5 r6 r7 r8 p f j s z z1 z2 z3 : F) : F :=
    ((((4*(a^2))*((t^2)*p))+
    ((-((8*t)*(p*(s*z))))+
    ((8*t)*(p*(s*z1)))))+
    (((4*t)*(f*(s*z)))+
    ((-((8*t)*(s*z1)))+
    ((4*t)*(s*z2)))))

noncomputable def firstFormP2j : Form65 :=
    (.add (.add (.mul (.mul (.lit 4) (powHW1j (.atom 2) 2)) (.mul (powHW1j (.atom 14) 2) (.atom 10)))
    (.add (negHW1j (.mul (.mul (.lit 8) (.atom 14)) (.mul (.atom 10) (.mul signForm2j (.atom 15)))))
    (.mul (.mul (.lit 8) (.atom 14)) (.mul (.atom 10) (.mul signForm2j (.atom 16))))))
    (.add (.mul (.mul (.lit 4) (.atom 14)) (.mul (.atom 11) (.mul signForm2j (.atom 15))))
    (.add (negHW1j (.mul (.mul (.lit 8) (.atom 14)) (.mul signForm2j (.atom 16))))
    (.mul (.mul (.lit 4) (.atom 14)) (.mul signForm2j (.atom 17))))))

noncomputable def forceP2j {F : Type} [Field F] (a b lam w t r5 r6 r7 r8 p f j s z z1 z2 z3 : F) : F :=
    (((((12*(a^2))*(w*(t^2)))+
    ((32*(a^2))*(p*s)))+
    ((-((4*(a^2))*(f*s)))+
    ((-(32*((a^2)*s)))+
    ((10*(w*t))*(p*(s*z))))))+
    ((((4*w)*(t*(s*z)))+
    (((18*w)*(t*(s*z1)))+
    (-((4*w)*(t*(s*z2))))))+
    ((-((8*t)*(z*z1)))+
    (((4*t)*(z*z2))+
    (4*(t*(z1^2)))))))

noncomputable def forceFormP2j : Form65 :=
    (.add (.add (.add (.mul (.mul (.lit 12) (powHW1j (.atom 2) 2)) (.mul (.atom 1) (powHW1j (.atom 14) 2)))
    (.mul (.mul (.lit 32) (powHW1j (.atom 2) 2)) (.mul (.atom 10) signForm2j)))
    (.add (negHW1j (.mul (.mul (.lit 4) (powHW1j (.atom 2) 2)) (.mul (.atom 11) signForm2j)))
    (.add (negHW1j (.mul (.lit 32) (.mul (powHW1j (.atom 2) 2) signForm2j)))
    (.mul (.mul (.lit 10) (.mul (.atom 1) (.atom 14))) (.mul (.atom 10) (.mul signForm2j (.atom 15)))))))
    (.add (.add (.mul (.mul (.lit 4) (.atom 1)) (.mul (.atom 14) (.mul signForm2j (.atom 15))))
    (.add (.mul (.mul (.lit 18) (.atom 1)) (.mul (.atom 14) (.mul signForm2j (.atom 16))))
    (negHW1j (.mul (.mul (.lit 4) (.atom 1)) (.mul (.atom 14) (.mul signForm2j (.atom 17)))))))
    (.add (negHW1j (.mul (.mul (.lit 8) (.atom 14)) (.mul (.atom 15) (.atom 16))))
    (.add (.mul (.mul (.lit 4) (.atom 14)) (.mul (.atom 15) (.atom 17)))
    (.mul (.lit 4) (.mul (.atom 14) (powHW1j (.atom 16) 2)))))))

noncomputable def gapP2j : Form65 :=
  subHW1j scaledFormP2j (.mul (.atom 9) (.add firstFormP2j (.mul (.atom 9) forceFormP2j)))

end QSR.Integration.Ord.AxisField.Lower
