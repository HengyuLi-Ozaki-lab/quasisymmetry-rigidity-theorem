import Integral2k
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 650000000
set_option maxRecDepth 190000
attribute [local instance] czW1f

noncomputable def deltaH2l {F : Type} [CommRing F] (a b lam w t r5 r6 r7 r8 p s z r X Y B dx dy ddy : F) : F :=
    (((((-((12*(B*(s^4)))*(z*((p^3)*t))))+
    ((24*(B*(s^4)))*(z*((p^2)*t))))+
    (((96*(B*(s^4)))*(z*(p*t)))+
    (((60*(B*(s^3)))*((z*p)*((t^3)*w)))+
    ((168*(B*(s^3)))*(z*((t^3)*w))))))+
    (((((192*s)*(X*Y))*((z*(a^2))*(r*((t^3)*w))))+
    ((-((480*(s*X))*((z*(a^2))*((t^3)*w))))+
    (-((960*(s*X))*((a^4)*(p*(t^2)))))))+
    ((((192*s)*((Y^3)*z))*(((a^2)*(r^2))*((t^3)*w)))+
    ((((576*s)*((Y^2)*z))*(((a^2)*p)*(r*((t^3)*w))))+
    (-((48*(s*(Y^2)))*((z*(a^2))*(r*(t^4)))))))))+
    ((((((2400*s)*((Y^2)*z))*(((a^2)*r)*((t^3)*w)))+
    ((((576*s)*(Y*z))*(((a^2)*dy)*(r*((t^3)*w))))+
    (((192*s)*(Y*z))*(((a^2)*(p^2))*((t^3)*w)))))+
    ((-((48*(s*Y))*((z*(a^2))*(p*(t^4)))))+
    ((((3552*s)*(Y*z))*(((a^2)*p)*((t^3)*w)))+
    (-((96*(s*Y))*(z*((a^2)*(t^4))))))))+
    ((((6720*(s*Y))*((z*(a^2))*((t^3)*w)))+
    (((192*(s*z))*(((a^2)*ddy)*((t^3)*w)))+
    (((576*s)*(z*(a^2)))*((dy*p)*((t^3)*w)))))+
    ((-((48*(s*z))*((a^2)*(dy*(t^4)))))+
    (((2400*(s*z))*(((a^2)*dy)*((t^3)*w)))+
    (-((192*s)*((a^4)*(dx*(t^2))))))))))

theorem deltaH2l_spec {F : Type} [CommRing F] (a b lam w t r5 r6 r7 r8 p s z r X Y B dx dy ddy A J : F)
    (sq : s^2+4*a^2=0) (eq : s*t-(4*(p+2)+r*B)*z=0)
    (hA : A*t^2-s=0) (hJ : J*s-a*(3*lam-r5)=0) :
    shiftH2k a b lam w t r5 r6 r7 r8 p s z r X Y B dx dy ddy A J=r*deltaH2l a b lam w t r5 r6 r7 r8 p s z r X Y B dx dy ddy := by
  unfold shiftH2k coefficientH2k deltaH2l
  simp only [f2k,j2k,d2k,g2k,i2k,dq2k,n2k,q2k,v2k]
  linear_combination (-192*a^2*p^4*s*t*z + 2304*a^2*p^2*s*t*z + 3072*a^2*p*s*t*z)*hA + (0)*hJ + (-48*a^2*p^3*s*t^2 + 96*a^2*p^2*s*t^2 + 384*a^2*p*s*t^2 - 48*p^4*s^2*t*z + 12*p^3*s^3*t^2 - 24*p^2*s^3*t^2 + 576*p^2*s^2*t*z + 240*p^2*s*t^3*w*z - 96*p*s^3*t^2 - 60*p*s^2*t^4*w + 768*p*s^2*t*z + 1152*p*s*t^3*w*z - 168*s^2*t^4*w + 1344*s*t^3*w*z)*sq + (-12*p^3*s^4*t + 24*p^2*s^4*t + 96*p*s^4*t + 60*p*s^3*t^3*w + 168*s^3*t^3*w)*eq

end QSR.Integration.Ord.AxisField.Lower
