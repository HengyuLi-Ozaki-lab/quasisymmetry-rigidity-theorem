import JetData2k
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 650000000
set_option maxRecDepth 190000
attribute [local instance] czW1f

noncomputable def coefficientP2k {F : Type} [CommRing F] (a b lam w t r5 r6 r7 r8 p f j s z z1 z2 z3 : F) : F :=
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

noncomputable def leadingP2k {F : Type} [CommRing F] (p r X Y B dx dy ddy : F) : F :=
  -8*B*p + 32*X + 32*Y^2*r + 96*Y*p + 64*Y + 32*dy

noncomputable def stepP2k {F : Type} [CommRing F] (a b lam w t r5 r6 r7 r8 p s z r X Y B E dx dy ddy : F) : F :=
  (s*t)*z*leadingP2k p r X Y B dx dy ddy+
    8*E*coefficientP2k a b lam w t r5 r6 r7 r8 p (f2k p (r*X)) (j2k p (r*X) (r*dx)) s z (z*d2k p (r*Y)) (z*g2k p (r*X) (r*Y) (r*dy)) (z*i2k p (r*X) (r*Y) (r*dx) (r*dy) (r*ddy))


end QSR.Integration.Ord.AxisField.Lower
