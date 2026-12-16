import JointCases150

noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 1600000000
set_option maxRecDepth 250000
attribute [local instance] czW1f
noncomputable def dx2k {F : Type} [Field F] (p t w A X Y B E : F) : F :=
  -B*(p + 2)/2 + E*(A*(4*p^3 + 8*p^2 - 16*p - 32) - 6*t + w*(5*p^2 + 10*p))/2 + X*(-3*p - 2) + Y*(2*p + 4)

noncomputable def dy2k {F : Type} [Field F] (p t w A X Y B E : F) : F :=
  B*p/4 - E*(A*(2*p^3 - 16*p^2 - 24*p + 32) - 5*p*w + t)/2 - X - Y*(3*p + 2)

noncomputable def obs2k {F : Type} [Field F] (p t w A J X Y B E : F) : F :=
  -768*A*E*p^3 + 576*A*E*p^2 + 4608*A*E*p + 768*A*E + 144*B*p - 144*B + 48*E*J*p^3 - 96*E*J*p^2 - 384*E*J*p + 120*E*p^3*w + 18*E*p^2*t + 120*E*p^2*w - 108*E*p*t + 1920*E*p*w - 288*E*t - 96*X*p - 480*X + 48*Y*p^2 - 672*Y*p + 192*Y

noncomputable def rOne2k {F : Type} [Field F] (p t w A J X Y B E : F) : F :=
  -48*A*E*p^5 + 2400*A*E*p^4 + 768*A*E*p^3 - 13056*A*E*p^2 - 8448*A*E*p + 1536*A*E + 12*B*p^3 - 408*B*p^2 + 240*B*p + 480*B - 192*E*J*p^4 + 1152*E*J*p^2 + 768*E*J*p - 480*E*p^4*w - 72*E*p^3*t - 1200*E*p^3*w + 264*E*p^2*t - 7680*E*p^2*w + 1200*E*p*t - 5760*E*p*w + 768*E*t + 336*X*p^2 + 1920*X*p + 1344*X - 240*Y*p^3 + 1632*Y*p^2 + 192*Y*p - 1152*Y


end QSR.Integration.Ord.AxisField.Lower
