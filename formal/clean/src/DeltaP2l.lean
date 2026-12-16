import Integral2k
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 650000000
set_option maxRecDepth 190000
attribute [local instance] czW1f

noncomputable def deltaP2l {F : Type} [CommRing F] (a b lam w t r5 r6 r7 r8 p s z r X Y B dx dy ddy : F) : F :=
    (((((8*(B*(s^3)))*(z*((p^2)*t)))+
    ((-((80*(B*(s^3)))*(z*(p*t))))+
    ((64*B)*((s^3)*(z*t)))))+
    (((-((24*(B*(s^2)))*(z*((t^3)*w))))+
    (-((16*B)*(s*((z^2)*(t^3))))))+
    ((-((32*(s^2))*(X*((a^2)*(t^2)))))+
    (-((32*((s^2)*(Y^2)))*((z*r)*((t^3)*w)))))))+
    (((-((32*((s^2)*Y))*((z*p)*((t^3)*w))))+
    (((16*((s^2)*Y))*(z*((t^3)*w)))+
    (-((32*((s^2)*z))*(dy*((t^3)*w))))))+
    ((((64*(s*(Y^2)))*((z^2)*(r*(t^3))))+
    ((32*(s*Y))*((z^2)*(p*(t^3)))))+
    (((192*s)*(Y*((z^2)*(t^3))))+
    ((32*s)*((z^2)*(dy*(t^3))))))))

theorem deltaP2l_spec {F : Type} [CommRing F] (a b lam w t r5 r6 r7 r8 p s z r X Y B dx dy ddy A J : F)
    (sq : s^2+4*a^2=0) (eq : s*t-(4*(p+2)+r*B)*z=0)
    (hA : A*t^2-s=0) (hJ : J*s-a*(3*lam-r5)=0) :
    shiftP2k a b lam w t r5 r6 r7 r8 p s z r X Y B dx dy ddy A J=r*deltaP2l a b lam w t r5 r6 r7 r8 p s z r X Y B dx dy ddy := by
  unfold shiftP2k coefficientP2k deltaP2l
  simp only [f2k,j2k,d2k,g2k,i2k,dq2k,n2k,q2k,v2k]
  linear_combination (-32*p^3*s^2*t*z + 256*p^2*s^2*t*z + 384*p*s^2*t*z - 512*s^2*t*z)*hA + (0)*hJ + (-8*p^2*s^2*t^2 + 80*p*s^2*t^2 - 64*s^2*t^2 + 24*s*t^4*w)*sq + (8*p^2*s^3*t - 80*p*s^3*t + 64*s^3*t - 24*s^2*t^3*w - 16*s*t^3*z)*eq

end QSR.Integration.Ord.AxisField.Lower
