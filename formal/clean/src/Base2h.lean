import JointCases145
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 180000000
set_option maxRecDepth 85000

noncomputable def obs2h {F : Type} [CommRing F] (p t m e : F) : F :=
    2*e*m*p
    -e*m*t
    +4*e*m
    -2*e*p^2
    -e*p*t
    +16*e*p
    -32*e
    -m^2*p
    +m^2*t
    -2*m^2
    +2*m*p^2
    -10*m*p
    +2*m*t
    +8*m
    -p^3
    -5*p*t
    +12*p
    +t^2
    -16*t
    +16

noncomputable def dt2h {F : Type} [CommRing F] (p t m e : F) : F :=
    -4*e*p
    +2*e*t
    -8*e
    +2*m*p
    -2*m*t
    +4*m
    -2*p*t

noncomputable def den2h {F : Type} [CommRing F] (p t m : F) : F :=
    2*m*p
    -m*t
    +4*m
    -2*p^2
    -p*t
    +16*p
    -32

noncomputable def free2h {F : Type} [CommRing F] (p t m : F) : F :=
    -m^2*p
    +m^2*t
    -2*m^2
    +2*m*p^2
    -10*m*p
    +2*m*t
    +8*m
    -p^3
    -5*p*t
    +12*p
    +t^2
    -16*t
    +16


end QSR.Integration.Ord.AxisField.Lower
