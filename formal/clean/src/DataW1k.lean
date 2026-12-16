import JointCases148
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 1600000000
set_option maxRecDepth 250000
attribute [local instance] czW1f
noncomputable def obs0W1k {F : Type} [Field F] (x y A B C : F) : F :=
  10*A - 13*B*y - 480*C*x^4 + 1680*C*x^3*y - 3548*C*x^2*y^2 + 3529*C*x*y^3 - 1688*C*y^4

noncomputable def obs1W1k {F : Type} [Field F] (x y A B C : F) : F :=
  20*A*x + 16*A*y - 78*B*x*y + 52*B*y^2 - 9600*C*x^5 + 43680*C*x^4*y - 112448*C*x^3*y^2 + 160686*C*x^2*y^3 - 133488*C*x*y^4 + 48488*C*y^5

noncomputable def obs2W1k {F : Type} [Field F] (x y A B C : F) : F :=
  160*A*x^2 + 92*A*x*y - 8*A*y^2 - 936*B*x^2*y + 1378*B*x*y^2 - 988*B*y^3 - 249600*C*x^6 + 1384320*C*x^5*y - 4211936*C*x^4*y^2 + 7647576*C*x^3*y^3 - 8797314*C*x^2*y^4 + 5883056*C*x*y^5 - 1795224*C*y^6

noncomputable def obs3W1k {F : Type} [Field F] (x y A B C : F) : F :=
  2240*A*x^3 + 576*A*x^2*y - 1288*A*x*y^2 + 2768*A*y^3 - 16848*B*x^3*y + 38896*B*x^2*y^2 - 48100*B*x*y^3 + 20904*B*y^4 - 7987200*C*x^7 + 52012800*C*x^6*y - 182519168*C*x^5*y^2 + 397415600*C*x^4*y^3 - 575344768*C*x^3*y^4 + 541699220*C*x^2*y^5 - 306088736*C*x*y^6 + 79378480*C*y^7


end QSR.Integration.Ord.AxisField.Lower
