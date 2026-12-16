import JetData2k
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 650000000
set_option maxRecDepth 190000
attribute [local instance] czW1f

noncomputable def coefficientH2k {F : Type} [CommRing F] (a b lam w t r5 r6 r7 r8 p f j s z z1 z2 z3 : F) : F :=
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

noncomputable def leadingH2k {F : Type} [CommRing F] (p r X Y B dx dy ddy : F) : F :=
  8*B*X*r + 8*B*p^2 - 64*B*p - 64*B - 128*X*p + 64*X + 32*Y^3*r^2 + 128*Y^2*p*r + 256*Y^2*r + 96*Y*dy*r + 32*Y*p^2 + 640*Y*p + 640*Y + 32*ddy - 32*dx + 128*dy*p + 256*dy

noncomputable def stepH2k {F : Type} [CommRing F] (a b lam w t r5 r6 r7 r8 p s z r X Y B E dx dy ddy : F) : F :=
  (-6*a^2*t)*z*leadingH2k p r X Y B dx dy ddy+
    8*E*coefficientH2k a b lam w t r5 r6 r7 r8 p (f2k p (r*X)) (j2k p (r*X) (r*dx)) s z (z*d2k p (r*Y)) (z*g2k p (r*X) (r*Y) (r*dy)) (z*i2k p (r*X) (r*Y) (r*dx) (r*dy) (r*ddy))


end QSR.Integration.Ord.AxisField.Lower
