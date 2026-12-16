import JointCases148
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 650000000
set_option maxRecDepth 190000
attribute [local instance] czW1f

noncomputable def rowP2j {F : Type} [Field F] (p t w A J X Y B E dx dy ddy : F) : F :=
  -896*A*E*p^2 - 1536*A*E*p + 512*A*E - 8*B*p + 4*E*p*t - 160*E*p*w + 40*E*t - 160*E*w + 64*X + 160*Y*p + 192*Y + 32*dy

noncomputable def rowH2j {F : Type} [Field F] (p t w A J X Y B E dx dy ddy : F) : F :=
  128*A*E*p^3 - 1536*A*E*p - 2048*A*E - 96*B*p - 96*B + 64*E*p^2*w - 1184*E*p*w - 32*E*t - 1664*E*w + 64*X*p + 512*X + 192*Y*p^2 + 1472*Y*p + 1664*Y + 32*ddy + 224*dy*p + 448*dy

noncomputable def rowG2j {F : Type} [Field F] (p t w A J X Y B E dx dy ddy : F) : F :=
  -5600*A*E*p^3 - 34656*A*E*p^2 - 38656*A*E*p + 16512*A*E - 30*B*p^2 + 206*B*p - 16*B - 384*E*J*p^2 - 960*E*J*p - 384*E*J - 3*E*p^2*t - 2080*E*p^2*w - 361*E*p*t - 1168*E*p*w - 982*E*t + 504*E*w - 144*X*p^2 - 1120*X*p - 1520*X - 72*Y*p^3 - 888*Y*p^2 - 3144*Y*p - 1936*Y - 24*ddy*p - 208*ddy - 48*dx*p - 320*dx - 144*dy*p^2 - 1560*dy*p - 1816*dy


end QSR.Integration.Ord.AxisField.Lower
