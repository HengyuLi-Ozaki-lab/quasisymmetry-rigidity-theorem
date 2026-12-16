import Rate2n
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 1800000000
set_option maxRecDepth 200000
attribute [local instance] czW1f

noncomputable def fixedZ2n {F : Type} [Field F] (a l d j w s : F) : F :=
    l^2+2*(a*l/s)*(d-4*j-7*w)

noncomputable def centerX2n {F : Type} [Field F] (p A t w d j : F) : F :=
    (d*p^2-4*d+p*t+10*p*w-4*t+20*w)/4

noncomputable def centerY2n {F : Type} [Field F] (p A t w d j : F) : F :=
    (32*A*p+64*A-8*j*p+4*d*p+4*d-20*p*w+t-20*w)/8

noncomputable def centerB2n {F : Type} [Field F] (p A t w d j : F) : F :=
    (8*A*p^2+32*A*p+32*A-8*j*p+6*d*p+8*d-20*p*w+3*t-40*w)/2

noncomputable def factorF2n {F : Type} [Field F] (C d j w L : F) : F :=
    5*C^2-16*C*j+13*C*d+5*C*w-16*j*d+96*j*w+16*L+8*d^2-40*d*w+96*w^2

noncomputable def factorG2n {F : Type} [Field F] (C d j w : F) : F :=
    (C+d-4*w)*(C-8*j+4*d-20*w)


end QSR.Integration.Ord.AxisField.Lower
