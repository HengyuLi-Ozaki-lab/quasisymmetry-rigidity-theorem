import JointCases150
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 650000000
set_option maxRecDepth 190000
attribute [local instance] czW1f

noncomputable def rowP2k {F : Type} [Field F] (p t w A J X Y B E dx dy ddy : F) : F :=
  32*A*E*p^3 - 256*A*E*p^2 - 384*A*E*p + 512*A*E - 8*B*p - 80*E*p*w + 16*E*t + 32*X + 96*Y*p + 64*Y + 32*dy

noncomputable def rowH2k {F : Type} [Field F] (p t w A J X Y B E dx dy ddy : F) : F :=
  -32*A*E*p^4 + 384*A*E*p^2 + 512*A*E*p + 8*B*p^2 - 64*B*p - 64*B + 240*E*p^2*w - 16*E*p*t - 64*E*t - 128*X*p + 64*X + 32*Y*p^2 + 640*Y*p + 640*Y + 32*ddy - 32*dx + 128*dy*p + 256*dy

noncomputable def rowG2k {F : Type} [Field F] (p t w A J X Y B E dx dy ddy : F) : F :=
  488*A*E*p^4 + 456*A*E*p^3 - 9504*A*E*p^2 - 11488*A*E*p + 10880*A*E - 26*B*p^2 + 222*B*p + 48*E*J*p^3 - 96*E*J*p^2 - 384*E*J*p + 60*E*p^3*w + 18*E*p^2*t - 740*E*p^2*w - 8*E*p*t + 1020*E*p*w - 236*E*t - 136*X*p - 536*X - 96*Y*p^3 - 520*Y*p^2 - 1880*Y*p - 1072*Y - 24*ddy*p - 208*ddy - 64*dx - 120*dy*p^2 - 984*dy*p - 760*dy


end QSR.Integration.Ord.AxisField.Lower
