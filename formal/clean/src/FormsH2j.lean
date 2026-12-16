import Slots2j
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 650000000
set_option maxRecDepth 190000
attribute [local instance] czW1f

noncomputable def unscaledH2j {F : Type} [Field F] (a b lam w t r5 r6 r7 r8 x p f j y v g i : F) : F :=
    ((((((-(624*((a^4)*(x^4))))+
    ((1352*(a^4))*((x^2)*p)))+
    ((-((376*(a^4))*(x*f)))+
    ((-(376*((a^4)*(p^2))))+
    (-(24*((a^4)*j))))))+
    (((-((12*((a^3)*b))*(t*((x^2)*y))))+
    (-((24*((a^3)*b))*(t*(x*v)))))+
    (((24*((a^3)*b))*(t*(p*y)))+
    ((-((192*((a^3)*lam))*((w*t)*(x*p))))+
    ((72*((a^3)*t))*(r7*(x*p)))))))+
    ((((-((60*((a^2)*(w^2)))*(t*((x^2)*y))))+
    (-((60*((a^2)*(w^2)))*(t*(x*v)))))+
    (((60*((a^2)*(w^2)))*(t*(p*y)))+
    (((60*((a^2)*w))*((t^2)*(x*y)))+
    ((6*(a^2))*(w*((t^2)*v))))))+
    ((((84*((a^2)*w))*(t*((x^2)*v)))+
    (((72*((a^2)*w))*((t*x)*(p*y)))+
    ((60*((a^2)*w))*(t*(x*g)))))+
    ((-((60*((a^2)*w))*(t*(f*y))))+
    (((48*(a^2))*((t^2)*((x^2)*y)))+
    ((12*(a^2))*((t^2)*(x*v))))))))+
    ((((((24*(a^2))*((t^2)*(p*y)))+
    (-((6*(a^2))*((t^2)*g))))+
    ((-((48*(a^2))*(t*((x^2)*g))))+
    ((-((48*((a^2)*t))*(x*(p*v))))+
    ((48*((a^2)*t))*(x*(f*y))))))+
    (((-((24*(a^2))*(t*(x*i))))+
    ((48*(a^2))*(t*((p^2)*y))))+
    ((-((24*(a^2))*(t*(p*g))))+
    (((24*(a^2))*(t*(f*v)))+
    ((24*(a^2))*(t*(j*y)))))))+
    ((((-((96*(a^2))*((x^2)*(y^2))))+
    ((308*(a^2))*(x*(y*v))))+
    ((-((18*(a^2))*(p*(y^2))))+
    ((-((82*(a^2))*(y*g)))+
    (-(70*((a^2)*(v^2)))))))+
    (((-((3*a)*(b*(t*(y^3)))))+
    ((-((48*(a*lam))*((w*t)*(y*v))))+
    ((18*(a*t))*(r7*(y*v)))))+
    ((-((15*(w^2))*(t*(y^3))))+
    (((39*w)*(t*((y^2)*v)))+
    (15*(y^4))))))))

noncomputable def scaledH2j {F : Type} [Field F] (a b lam w t r5 r6 r7 r8 x P N J y v g i e : F) : F :=
    ((((((-((624*(a^4))*((x^4)*(e^2))))+
    ((1352*(a^4))*((x^2)*(P*(e^2)))))+
    ((-((376*(a^4))*(x*(N*(e^2)))))+
    ((-((376*(a^4))*((P^2)*(e^2))))+
    (-((24*(a^4))*(J*(e^2)))))))+
    (((-((12*((a^3)*b))*((t*(x^2))*(y*(e^2)))))+
    (-((24*((a^3)*b))*((t*x)*(v*(e^2))))))+
    (((24*((a^3)*b))*((t*P)*(y*(e^2))))+
    ((-(((192*(a^3))*(lam*w))*((t*x)*(P*(e^2)))))+
    ((72*((a^3)*t))*((r7*x)*(P*(e^2))))))))+
    ((((-((60*((a^2)*(w^2)))*((t*(x^2))*(y*(e^2)))))+
    (-((60*((a^2)*(w^2)))*((t*x)*(v*(e^2))))))+
    (((60*((a^2)*(w^2)))*((t*P)*(y*(e^2))))+
    (((60*((a^2)*w))*(((t^2)*x)*(y*(e^2))))+
    ((6*((a^2)*w))*((t^2)*(v*(e^2)))))))+
    ((((84*((a^2)*w))*((t*(x^2))*(v*e)))+
    ((((72*(a^2))*(w*t))*((x*P)*(y*e)))+
    ((60*((a^2)*w))*((t*x)*(g*e)))))+
    ((-((60*((a^2)*w))*((t*N)*(y*e))))+
    (((48*((a^2)*(t^2)))*((x^2)*(y*e)))+
    ((12*((a^2)*(t^2)))*(x*(v*e))))))))+
    ((((((24*((a^2)*(t^2)))*(P*(y*e)))+
    (-((6*(a^2))*((t^2)*(g*e)))))+
    ((-((48*(a^2))*(t*((x^2)*g))))+
    ((-((48*((a^2)*t))*(x*(P*v))))+
    ((48*((a^2)*t))*(x*(N*y))))))+
    (((-((24*(a^2))*(t*(x*i))))+
    ((48*(a^2))*(t*((P^2)*y))))+
    ((-((24*(a^2))*(t*(P*g))))+
    (((24*(a^2))*(t*(N*v)))+
    ((24*(a^2))*(t*(J*y)))))))+
    ((((-((96*(a^2))*((x^2)*((y^2)*(e^2)))))+
    ((308*((a^2)*x))*(y*(v*(e^2)))))+
    ((-((18*(a^2))*(P*((y^2)*(e^2)))))+
    ((-((82*(a^2))*(y*(g*(e^2)))))+
    (-((70*(a^2))*((v^2)*(e^2)))))))+
    (((-((3*(a*b))*(t*((y^3)*(e^2)))))+
    ((-(((48*a)*(lam*w))*((t*y)*(v*(e^2)))))+
    ((18*(a*t))*((r7*y)*(v*(e^2))))))+
    ((-((15*(w^2))*(t*((y^3)*(e^2)))))+
    (((39*(w*t))*((y^2)*(v*e)))+
    (15*((y^4)*(e^2)))))))))

noncomputable def scaledFormH2j : Form65 :=
    (.add (.add (.add (.add (.add (negHW1j (.mul (.mul (.lit 624) (powHW1j (.atom 2) 4)) (.mul (powHW1j x0Form2j 4) (powHW1j (.atom 9) 2))))
    (.mul (.mul (.lit 1352) (powHW1j (.atom 2) 4)) (.mul (powHW1j x0Form2j 2) (.mul x1Form2j (powHW1j (.atom 9) 2)))))
    (.add (negHW1j (.mul (.mul (.lit 376) (powHW1j (.atom 2) 4)) (.mul x0Form2j (.mul x2Form2j (powHW1j (.atom 9) 2)))))
    (.add (negHW1j (.mul (.mul (.lit 376) (powHW1j (.atom 2) 4)) (.mul (powHW1j x1Form2j 2) (powHW1j (.atom 9) 2))))
    (negHW1j (.mul (.mul (.lit 24) (powHW1j (.atom 2) 4)) (.mul x3Form2j (powHW1j (.atom 9) 2)))))))
    (.add (.add (negHW1j (.mul (.mul (.lit 12) (.mul (powHW1j (.atom 2) 3) (.atom 3))) (.mul (.mul (.atom 14) (powHW1j x0Form2j 2)) (.mul v0Form2j (powHW1j (.atom 9) 2)))))
    (negHW1j (.mul (.mul (.lit 24) (.mul (powHW1j (.atom 2) 3) (.atom 3))) (.mul (.mul (.atom 14) x0Form2j) (.mul v1Form2j (powHW1j (.atom 9) 2))))))
    (.add (.mul (.mul (.lit 24) (.mul (powHW1j (.atom 2) 3) (.atom 3))) (.mul (.mul (.atom 14) x1Form2j) (.mul v0Form2j (powHW1j (.atom 9) 2))))
    (.add (negHW1j (.mul (.mul (.mul (.lit 192) (powHW1j (.atom 2) 3)) (.mul (.atom 4) (.atom 1))) (.mul (.mul (.atom 14) x0Form2j) (.mul x1Form2j (powHW1j (.atom 9) 2)))))
    (.mul (.mul (.lit 72) (.mul (powHW1j (.atom 2) 3) (.atom 14))) (.mul (.mul (.atom 7) x0Form2j) (.mul x1Form2j (powHW1j (.atom 9) 2))))))))
    (.add (.add (.add (negHW1j (.mul (.mul (.lit 60) (.mul (powHW1j (.atom 2) 2) (powHW1j (.atom 1) 2))) (.mul (.mul (.atom 14) (powHW1j x0Form2j 2)) (.mul v0Form2j (powHW1j (.atom 9) 2)))))
    (negHW1j (.mul (.mul (.lit 60) (.mul (powHW1j (.atom 2) 2) (powHW1j (.atom 1) 2))) (.mul (.mul (.atom 14) x0Form2j) (.mul v1Form2j (powHW1j (.atom 9) 2))))))
    (.add (.mul (.mul (.lit 60) (.mul (powHW1j (.atom 2) 2) (powHW1j (.atom 1) 2))) (.mul (.mul (.atom 14) x1Form2j) (.mul v0Form2j (powHW1j (.atom 9) 2))))
    (.add (.mul (.mul (.lit 60) (.mul (powHW1j (.atom 2) 2) (.atom 1))) (.mul (.mul (powHW1j (.atom 14) 2) x0Form2j) (.mul v0Form2j (powHW1j (.atom 9) 2))))
    (.mul (.mul (.lit 6) (.mul (powHW1j (.atom 2) 2) (.atom 1))) (.mul (powHW1j (.atom 14) 2) (.mul v1Form2j (powHW1j (.atom 9) 2)))))))
    (.add (.add (.mul (.mul (.lit 84) (.mul (powHW1j (.atom 2) 2) (.atom 1))) (.mul (.mul (.atom 14) (powHW1j x0Form2j 2)) (.mul v1Form2j (.atom 9))))
    (.add (.mul (.mul (.mul (.lit 72) (powHW1j (.atom 2) 2)) (.mul (.atom 1) (.atom 14))) (.mul (.mul x0Form2j x1Form2j) (.mul v0Form2j (.atom 9))))
    (.mul (.mul (.lit 60) (.mul (powHW1j (.atom 2) 2) (.atom 1))) (.mul (.mul (.atom 14) x0Form2j) (.mul v2Form2j (.atom 9))))))
    (.add (negHW1j (.mul (.mul (.lit 60) (.mul (powHW1j (.atom 2) 2) (.atom 1))) (.mul (.mul (.atom 14) x2Form2j) (.mul v0Form2j (.atom 9)))))
    (.add (.mul (.mul (.lit 48) (.mul (powHW1j (.atom 2) 2) (powHW1j (.atom 14) 2))) (.mul (powHW1j x0Form2j 2) (.mul v0Form2j (.atom 9))))
    (.mul (.mul (.lit 12) (.mul (powHW1j (.atom 2) 2) (powHW1j (.atom 14) 2))) (.mul x0Form2j (.mul v1Form2j (.atom 9)))))))))
    (.add (.add (.add (.add (.mul (.mul (.lit 24) (.mul (powHW1j (.atom 2) 2) (powHW1j (.atom 14) 2))) (.mul x1Form2j (.mul v0Form2j (.atom 9))))
    (negHW1j (.mul (.mul (.lit 6) (powHW1j (.atom 2) 2)) (.mul (powHW1j (.atom 14) 2) (.mul v2Form2j (.atom 9))))))
    (.add (negHW1j (.mul (.mul (.lit 48) (powHW1j (.atom 2) 2)) (.mul (.atom 14) (.mul (powHW1j x0Form2j 2) v2Form2j))))
    (.add (negHW1j (.mul (.mul (.lit 48) (.mul (powHW1j (.atom 2) 2) (.atom 14))) (.mul x0Form2j (.mul x1Form2j v1Form2j))))
    (.mul (.mul (.lit 48) (.mul (powHW1j (.atom 2) 2) (.atom 14))) (.mul x0Form2j (.mul x2Form2j v0Form2j))))))
    (.add (.add (negHW1j (.mul (.mul (.lit 24) (powHW1j (.atom 2) 2)) (.mul (.atom 14) (.mul x0Form2j v3Form2j))))
    (.mul (.mul (.lit 48) (powHW1j (.atom 2) 2)) (.mul (.atom 14) (.mul (powHW1j x1Form2j 2) v0Form2j))))
    (.add (negHW1j (.mul (.mul (.lit 24) (powHW1j (.atom 2) 2)) (.mul (.atom 14) (.mul x1Form2j v2Form2j))))
    (.add (.mul (.mul (.lit 24) (powHW1j (.atom 2) 2)) (.mul (.atom 14) (.mul x2Form2j v1Form2j)))
    (.mul (.mul (.lit 24) (powHW1j (.atom 2) 2)) (.mul (.atom 14) (.mul x3Form2j v0Form2j)))))))
    (.add (.add (.add (negHW1j (.mul (.mul (.lit 96) (powHW1j (.atom 2) 2)) (.mul (powHW1j x0Form2j 2) (.mul (powHW1j v0Form2j 2) (powHW1j (.atom 9) 2)))))
    (.mul (.mul (.lit 308) (.mul (powHW1j (.atom 2) 2) x0Form2j)) (.mul v0Form2j (.mul v1Form2j (powHW1j (.atom 9) 2)))))
    (.add (negHW1j (.mul (.mul (.lit 18) (powHW1j (.atom 2) 2)) (.mul x1Form2j (.mul (powHW1j v0Form2j 2) (powHW1j (.atom 9) 2)))))
    (.add (negHW1j (.mul (.mul (.lit 82) (powHW1j (.atom 2) 2)) (.mul v0Form2j (.mul v2Form2j (powHW1j (.atom 9) 2)))))
    (negHW1j (.mul (.mul (.lit 70) (powHW1j (.atom 2) 2)) (.mul (powHW1j v1Form2j 2) (powHW1j (.atom 9) 2)))))))
    (.add (.add (negHW1j (.mul (.mul (.lit 3) (.mul (.atom 2) (.atom 3))) (.mul (.atom 14) (.mul (powHW1j v0Form2j 3) (powHW1j (.atom 9) 2)))))
    (.add (negHW1j (.mul (.mul (.mul (.lit 48) (.atom 2)) (.mul (.atom 4) (.atom 1))) (.mul (.mul (.atom 14) v0Form2j) (.mul v1Form2j (powHW1j (.atom 9) 2)))))
    (.mul (.mul (.lit 18) (.mul (.atom 2) (.atom 14))) (.mul (.mul (.atom 7) v0Form2j) (.mul v1Form2j (powHW1j (.atom 9) 2))))))
    (.add (negHW1j (.mul (.mul (.lit 15) (powHW1j (.atom 1) 2)) (.mul (.atom 14) (.mul (powHW1j v0Form2j 3) (powHW1j (.atom 9) 2)))))
    (.add (.mul (.mul (.lit 39) (.mul (.atom 1) (.atom 14))) (.mul (powHW1j v0Form2j 2) (.mul v1Form2j (.atom 9))))
    (.mul (.lit 15) (.mul (powHW1j v0Form2j 4) (powHW1j (.atom 9) 2)))))))))

noncomputable def firstH2j {F : Type} [Field F] (a b lam w t r5 r6 r7 r8 p f j s z z1 z2 z3 : F) : F :=
    (((((36*(a^2))*((t^2)*(p*s)))+
    (-((6*(a^2))*((t^2)*(f*s)))))+
    (((48*(a^2))*((t^2)*s))+
    (((48*(a^2))*(t*((p^2)*z)))+
    (-((48*(a^2))*(t*(p*z1)))))))+
    (((-((24*(a^2))*(t*(p*z2))))+
    (((48*(a^2))*(t*(f*z)))+
    ((24*(a^2))*(t*(f*z1)))))+
    (((24*(a^2))*(t*(j*z)))+
    ((-((48*(a^2))*(t*z2)))+
    (-((24*(a^2))*(t*z3)))))))

noncomputable def firstFormH2j : Form65 :=
    (.add (.add (.add (.mul (.mul (.lit 36) (powHW1j (.atom 2) 2)) (.mul (powHW1j (.atom 14) 2) (.mul (.atom 10) signForm2j)))
    (negHW1j (.mul (.mul (.lit 6) (powHW1j (.atom 2) 2)) (.mul (powHW1j (.atom 14) 2) (.mul (.atom 11) signForm2j)))))
    (.add (.mul (.mul (.lit 48) (powHW1j (.atom 2) 2)) (.mul (powHW1j (.atom 14) 2) signForm2j))
    (.add (.mul (.mul (.lit 48) (powHW1j (.atom 2) 2)) (.mul (.atom 14) (.mul (powHW1j (.atom 10) 2) (.atom 15))))
    (negHW1j (.mul (.mul (.lit 48) (powHW1j (.atom 2) 2)) (.mul (.atom 14) (.mul (.atom 10) (.atom 16))))))))
    (.add (.add (negHW1j (.mul (.mul (.lit 24) (powHW1j (.atom 2) 2)) (.mul (.atom 14) (.mul (.atom 10) (.atom 17)))))
    (.add (.mul (.mul (.lit 48) (powHW1j (.atom 2) 2)) (.mul (.atom 14) (.mul (.atom 11) (.atom 15))))
    (.mul (.mul (.lit 24) (powHW1j (.atom 2) 2)) (.mul (.atom 14) (.mul (.atom 11) (.atom 16))))))
    (.add (.mul (.mul (.lit 24) (powHW1j (.atom 2) 2)) (.mul (.atom 14) (.mul (.atom 12) (.atom 15))))
    (.add (negHW1j (.mul (.mul (.lit 48) (powHW1j (.atom 2) 2)) (.mul (.atom 14) (.atom 17))))
    (negHW1j (.mul (.mul (.lit 24) (powHW1j (.atom 2) 2)) (.mul (.atom 14) (.atom 18))))))))

noncomputable def forceH2j {F : Type} [Field F] (a b lam w t r5 r6 r7 r8 p f j s z z1 z2 z3 : F) : F :=
    (((((-(96*((a^4)*(p^2))))+
    (192*((a^4)*p)))+
    ((-(48*((a^4)*f)))+
    (-(24*((a^4)*j)))))+
    (((-((30*((a^2)*w))*((t^2)*(p*s))))+
    (-((84*(a^2))*(w*((t^2)*s)))))+
    ((-((240*((a^2)*w))*(t*(p*z))))+
    ((48*((a^2)*w))*(t*(p*z1))))))+
    ((((-((108*((a^2)*w))*(t*(f*z))))+
    (-((72*(a^2))*(w*(t*z1)))))+
    (((156*(a^2))*(w*(t*z2)))+
    ((24*(a^2))*(w*(t*z3)))))+
    ((((24*(a^2))*((t^2)*(p*z)))+
    ((48*(a^2))*((t^2)*z)))+
    (((12*(a^2))*((t^2)*z1))+
    (-((6*(a^2))*((t^2)*z2)))))))

noncomputable def forceFormH2j : Form65 :=
    (.add (.add (.add (.add (negHW1j (.mul (.lit 96) (.mul (powHW1j (.atom 2) 4) (powHW1j (.atom 10) 2))))
    (.mul (.lit 192) (.mul (powHW1j (.atom 2) 4) (.atom 10))))
    (.add (negHW1j (.mul (.lit 48) (.mul (powHW1j (.atom 2) 4) (.atom 11))))
    (negHW1j (.mul (.lit 24) (.mul (powHW1j (.atom 2) 4) (.atom 12))))))
    (.add (.add (negHW1j (.mul (.mul (.lit 30) (.mul (powHW1j (.atom 2) 2) (.atom 1))) (.mul (powHW1j (.atom 14) 2) (.mul (.atom 10) signForm2j))))
    (negHW1j (.mul (.mul (.lit 84) (powHW1j (.atom 2) 2)) (.mul (.atom 1) (.mul (powHW1j (.atom 14) 2) signForm2j)))))
    (.add (negHW1j (.mul (.mul (.lit 240) (.mul (powHW1j (.atom 2) 2) (.atom 1))) (.mul (.atom 14) (.mul (.atom 10) (.atom 15)))))
    (.mul (.mul (.lit 48) (.mul (powHW1j (.atom 2) 2) (.atom 1))) (.mul (.atom 14) (.mul (.atom 10) (.atom 16)))))))
    (.add (.add (.add (negHW1j (.mul (.mul (.lit 108) (.mul (powHW1j (.atom 2) 2) (.atom 1))) (.mul (.atom 14) (.mul (.atom 11) (.atom 15)))))
    (negHW1j (.mul (.mul (.lit 72) (powHW1j (.atom 2) 2)) (.mul (.atom 1) (.mul (.atom 14) (.atom 16))))))
    (.add (.mul (.mul (.lit 156) (powHW1j (.atom 2) 2)) (.mul (.atom 1) (.mul (.atom 14) (.atom 17))))
    (.mul (.mul (.lit 24) (powHW1j (.atom 2) 2)) (.mul (.atom 1) (.mul (.atom 14) (.atom 18))))))
    (.add (.add (.mul (.mul (.lit 24) (powHW1j (.atom 2) 2)) (.mul (powHW1j (.atom 14) 2) (.mul (.atom 10) (.atom 15))))
    (.mul (.mul (.lit 48) (powHW1j (.atom 2) 2)) (.mul (powHW1j (.atom 14) 2) (.atom 15))))
    (.add (.mul (.mul (.lit 12) (powHW1j (.atom 2) 2)) (.mul (powHW1j (.atom 14) 2) (.atom 16)))
    (negHW1j (.mul (.mul (.lit 6) (powHW1j (.atom 2) 2)) (.mul (powHW1j (.atom 14) 2) (.atom 17))))))))

noncomputable def gapH2j : Form65 :=
  subHW1j scaledFormH2j (.mul (.atom 9) (.add firstFormH2j (.mul (.atom 9) forceFormH2j)))

end QSR.Integration.Ord.AxisField.Lower
