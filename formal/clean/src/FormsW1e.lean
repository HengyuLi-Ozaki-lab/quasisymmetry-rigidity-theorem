import AssemblyW1d
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 350000000
set_option maxRecDepth 96000

noncomputable def rW1e {F : Type} [Field F] (u d f m y z t : F) : F :=
    9*d^2*y+10*d^2+3*d*f
    +12*d*u*y^2+60*d*u*y
    +7*d*u*z+22*d*u
    +9*f*u*y+10*f*u
    +m*u+t*u^2
    +4*t+20*u^2*y^2
    +3*u^2*y*z+32*u^2*y
    +12*u^2*z+4*u^2
    -64*y^2+12*y*z
    +164*y-36*z
    -80

noncomputable def gW1e {F : Type} [Field F] (u d f m y z t : F) : F :=
    117*d^2*u^2+144*d^2*y^2+1056*d^2*y
    +48*d^2*z+872*d^2
    +144*d*f*y+348*d*f
    +12*d*m+12*d*t*u
    +441*d*u^3*y+570*d*u^3
    +36*d*u*y^3+1524*d*u*y^2
    +120*d*u*y*z+6408*d*u*y
    +752*d*u*z+944*d*u
    +12*f^2+69*f*u^3
    +72*f*u*y^2+1140*f*u*y
    +24*f*u*z+956*f*u
    +12*m*u*y+128*m*u
    +12*t*u^2*y+80*t*u^2
    +48*t*y+176*t
    +117*u^4*y^2+702*u^4*y
    +69*u^4*z+288*u^4
    +12*u^2*y^3+3040*u^2*y^2
    +264*u^2*y*z+628*u^2*y
    +12*u^2*z^2+1512*u^2*z
    +668*u^2-384*y^3
    +640*y^2-384*y*z
    +4672*y+48*z^2
    -1200*z-4000

end QSR.Integration.Ord.AxisField.Lower
