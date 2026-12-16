import JetData2j
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 650000000
set_option maxRecDepth 190000
attribute [local instance] czW1f

noncomputable def coefficientP2j {F : Type} [CommRing F] (a b lam w t r5 r6 r7 r8 p f j s z z1 z2 z3 : F) : F :=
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

noncomputable def leadingP2j {F : Type} [CommRing F] (p r X Y B dx dy ddy : F) : F :=
  -8*B*p + 64*X + 32*Y^2*r + 160*Y*p + 192*Y + 32*dy

noncomputable def stepP2j {F : Type} [CommRing F] (a b lam w t r5 r6 r7 r8 p s z r X Y B E dx dy ddy : F) : F :=
  (s*t)*z*leadingP2j p r X Y B dx dy ddy+
    8*E*coefficientP2j a b lam w t r5 r6 r7 r8 p (f2j p (r*X)) (j2j p (r*X) (r*dx)) s z (z*d2j p (r*Y)) (z*g2j p (r*X) (r*Y) (r*dy)) (z*i2j p (r*X) (r*Y) (r*dx) (r*dy) (r*ddy))


end QSR.Integration.Ord.AxisField.Lower
