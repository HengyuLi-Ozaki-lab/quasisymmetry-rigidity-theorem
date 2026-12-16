import AnchorW2c
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 360000000
set_option maxRecDepth 45000

noncomputable def row0W2d {F : Type} [Field F] (r p c q : F) :=
    4*c^4*r^3+c^4*r^2+4*c^3*p*r^2-11*c^3*r^3
    -3*c^3*r^2+16*c^2*p^2*r^2+6*c^2*p^2*r+3*c^2*p*r^3
    -21*c^2*p*r^2-4*c^2*p*r+6*c^2*q*r^2+2*c^2*q*r
    +16*c^2*r^4+40*c^2*r^3+16*c^2*r^2-8*c*p^3*r^2
    +12*c*p^3*r-14*c*p^2*r^3-15*c*p^2*r^2-17*c*p^2*r
    -4*c*p*q*r^2+4*c*p*q*r+18*c*p*r^3+40*c*p*r^2
    +6*c*p*r-7*c*q*r^3-10*c*q*r^2-3*c*q*r
    -12*c*r^4-40*c*r^3-28*c*r^2+4*p^4*r^2
    +4*p^4*r+9*p^4-17*p^3*r^2-25*p^3*r
    -12*p^3+4*p^2*q*r^2+6*p^2*q*r+6*p^2*q
    +36*p^2*r^3+88*p^2*r^2+64*p^2*r+4*p^2
    -8*p*q*r^2-12*p*q*r-4*p*q-2*p*r^4
    +2*p*r^3-6*p*r^2-10*p*r+q^2*r^2
    +2*q^2*r+q^2+16*q*r^3+32*q*r^2
    +16*q*r+8*r^4+8*r^3-8*r^2
    -8*r

noncomputable def row1W2d {F : Type} [Field F] (r p c q : F) :=
    -9*c^4*r^2-8*c^3*p*r^2-16*c^3*p*r-96*c^3*r^3
    -79*c^3*r^2-23*c^3*r+64*c^2*p^2*r^2-26*c^2*p^2*r
    -221*c^2*p*r^2-33*c^2*p*r+32*c^2*q*r^2-8*c^2*q*r
    -48*c^2*r^3+16*c^2*r^2+8*c^2*r+120*c*p^3*r
    -48*c*p^3-158*c*p^2*r^2-451*c*p^2*r-37*c*p^2
    +64*c*p*q*r-16*c*p*q+32*c*p*r^3-142*c*p*r^2
    -16*c*p*r+46*c*p-63*c*q*r^2-86*c*q*r
    -23*c*q+4*c*r^3+120*c*r^2+116*c*r
    +16*p^4*r+95*p^4-48*p^3*r^2-217*p^3*r
    -277*p^3+8*p^2*q*r+48*p^2*q+4*p^2*r^3
    -120*p^2*r^2-448*p^2*r-268*p^2-24*p*q*r^2
    -88*p*q*r-64*p*q-6*p*r^3-50*p*r^2
    +30*p*r+74*p+2*q*r^3-62*q*r^2
    -130*q*r-66*q-40*r^3-40*r^2
    +40*r+40

noncomputable def ecW2d {F : Type} [Field F] (r p c q : F) :=
    -2*c^2*r-c*p*r+2*c*r-3*p^2
    +2*p-q

noncomputable def qcW2d {F : Type} [Field F] (r p c q : F) :=
    3*c^3*r-c^2*p*r-8*c^2*r-2*c*p^2*r
    +9*c*p^2+6*c*p*r-6*c*p-c*q*r
    +3*c*q+8*c*r-6*p^3*r-15*p^3
    -6*p^2*r-2*p^2-7*p*q*r-11*p*q
    +8*p-2*q*r-2*q

noncomputable def row2W2d {F : Type} [Field F] (r p c q : F) :=
    132*c^5*r^3+12*c^5*r^2-8*c^4*p*r^3+272*c^4*p*r^2
    +96*c^4*r^4-331*c^4*r^3-107*c^4*r^2-8*c^3*p^2*r^3
    +496*c^3*p^2*r^2+264*c^3*p^2*r+864*c^3*p*r^4+1824*c^3*p*r^3
    -184*c^3*p*r^2-24*c^3*p*r-40*c^3*q*r^3+132*c^3*q*r^2
    +12*c^3*q*r-930*c^3*r^4-655*c^3*r^3-144*c^3*r^2
    -99*c^3*r-576*c^2*p^3*r^3-1032*c^2*p^3*r^2+744*c^2*p^3*r
    +2424*c^2*p^2*r^3+3266*c^2*p^2*r^2-598*c^2*p^2*r-288*c^2*p*q*r^3
    -516*c^2*p*q*r^2+252*c^2*p*q*r+326*c^2*p*r^4-2849*c^2*p*r^3
    -2096*c^2*p*r^2+119*c^2*p*r+212*c^2*q*r^3+144*c^2*q*r^2
    -68*c^2*q*r+384*c^2*r^5+784*c^2*r^4+176*c^2*r^3
    -216*c^2*r^2+8*c^2*r-984*c*p^4*r^2-1460*c*p^4*r
    +684*c*p^4+1056*c*p^3*r^3+5168*c*p^3*r^2+4456*c*p^3*r
    -456*c*p^3-528*c*p^2*q*r^2-780*c*p^2*q*r+228*c*p^2*q
    -540*c*p^2*r^4-284*c*p^2*r^3-3533*c*p^2*r^2-3126*c*p^2*r
    -297*c*p^2+384*c*p*q*r^3+1328*c*p*q*r^2+944*c*p*q*r
    +636*c*p*r^4-42*c*p*r^3-2290*c*p*r^2-1414*c*p*r
    +198*c*p-126*c*q*r^4-429*c*q*r^3-579*c*q*r^2
    -375*c*q*r-99*c*q-288*c*r^5-1188*c*r^4
    -1084*c*r^3+244*c*r^2+428*c*r-144*p^5*r^2
    -928*p^5*r-1144*p^5+432*p^4*r^3+2312*p^4*r^2
    +4701*p^4*r+2981*p^4-72*p^3*q*r^2-468*p^3*q*r
    -556*p^3*q-36*p^3*r^4-138*p^3*r^3+1075*p^3*r^2
    +768*p^3*r-89*p^3+216*p^2*q*r^3+964*p^2*q*r^2
    +1560*p^2*q*r+812*p^2*q+920*p^2*r^4+2804*p^2*r^3
    +1120*p^2*r^2-2740*p^2*r-1976*p^2-18*p*q*r^4
    -16*p*q*r^3+108*p*q*r^2+192*p*q*r+86*p*q
    -48*p*r^5+158*p*r^4+72*p*r^3-460*p*r^2
    -264*p*r+62*p+374*q*r^4+844*q*r^3
    +288*q*r^2-460*q*r-278*q+192*r^5
    +200*r^4-368*r^3-384*r^2+176*r
    +184

noncomputable def derivative1W2d {F : Type} [Field F] (r p c q e Q : F) :=
    32*Q*c^2*r^2-8*Q*c^2*r+64*Q*c*p*r-16*Q*c*p
    -63*Q*c*r^2-86*Q*c*r-23*Q*c+8*Q*p^2*r
    +48*Q*p^2-24*Q*p*r^2-88*Q*p*r-64*Q*p
    +2*Q*r^3-62*Q*r^2-130*Q*r-66*Q
    -36*c^5*r^2+4*c^4*p*r^2-32*c^4*p*r-576*c^4*r^3
    -316*c^4*r^2-46*c^4*r-36*c^3*e*r^2+288*c^3*p^2*r^2
    -20*c^3*p^2*r+576*c^3*p*r^3-568*c^3*p*r^2-20*c^3*p*r
    +120*c^3*q*r^2-32*c^3*q*r-288*c^3*r^3+64*c^3*r^2
    +16*c^3*r-24*c^2*e*p*r^2-48*c^2*e*p*r-288*c^2*e*r^3
    -237*c^2*e*r^2-69*c^2*e*r-256*c^2*p^3*r^2+292*c^2*p^3*r
    +252*c^2*p^2*r^2-836*c^2*p^2*r+92*c^2*p*q*r+480*c^2*p*r^3
    -632*c^2*p*r^2-48*c^2*p*r-473*c^2*q*r^2-205*c^2*q*r
    +24*c^2*r^3+480*c^2*r^2+232*c^2*r+128*c*e*p^2*r^2
    -52*c*e*p^2*r-442*c*e*p*r^2-66*c*e*p*r+64*c*e*q*r^2
    -16*c*e*q*r-96*c*e*r^3+32*c*e*r^2+16*c*e*r
    -208*c*p^4*r+440*c*p^3*r^2+468*c*p^3*r+248*c*p^2*q*r
    -144*c*p^2*q-168*c*p^2*r^3+88*c*p^2*r^2-864*c*p^2*r
    -160*c*p*q*r^2-906*c*p*q*r-74*c*p*q-60*c*p*r^3
    -680*c*p*r^2-172*c*p*r+64*c*q^2*r-16*c*q^2
    +44*c*q*r^3-390*c*q*r^2-276*c*q*r+46*c*q
    -240*c*r^3-160*c*r^2+80*c*r+120*e*p^3*r
    -48*e*p^3-158*e*p^2*r^2-451*e*p^2*r-37*e*p^2
    +64*e*p*q*r-16*e*p*q+32*e*p*r^3-142*e*p*r^2
    -16*e*p*r+46*e*p-63*e*q*r^2-86*e*q*r
    -23*e*q+4*e*r^3+120*e*r^2+116*e*r
    -32*p^5*r+192*p^4*r^2+434*p^4*r+48*p^3*q*r
    +380*p^3*q-24*p^3*r^3+480*p^3*r^2+896*p^3*r
    -48*p^2*q*r^2-475*p^2*q*r-831*p^2*q+36*p^2*r^3
    +200*p^2*r^2-60*p^2*r+16*p*q^2*r+96*p*q^2
    -4*p*q*r^3+8*p*q*r^2-636*p*q*r-536*p*q
    +240*p*r^3+160*p*r^2-80*p*r-24*q^2*r^2
    -88*q^2*r-64*q^2-6*q*r^3-50*q*r^2
    +30*q*r+74*q

noncomputable def dc1W2d {F : Type} [Field F] (r p c q : F) :=
    -36*c^3*r^2-24*c^2*p*r^2-48*c^2*p*r-288*c^2*r^3
    -237*c^2*r^2-69*c^2*r+128*c*p^2*r^2-52*c*p^2*r
    -442*c*p*r^2-66*c*p*r+64*c*q*r^2-16*c*q*r
    -96*c*r^3+32*c*r^2+16*c*r+120*p^3*r
    -48*p^3-158*p^2*r^2-451*p^2*r-37*p^2
    +64*p*q*r-16*p*q+32*p*r^3-142*p*r^2
    -16*p*r+46*p-63*q*r^2-86*q*r
    -23*q+4*r^3+120*r^2+116*r

noncomputable def dq1W2d {F : Type} [Field F] (r p c q : F) :=
    32*c^2*r^2-8*c^2*r+64*c*p*r-16*c*p
    -63*c*r^2-86*c*r-23*c+8*p^2*r
    +48*p^2-24*p*r^2-88*p*r-64*p
    +2*r^3-62*r^2-130*r-66

end QSR.Integration.Ord.AxisField.Lower
