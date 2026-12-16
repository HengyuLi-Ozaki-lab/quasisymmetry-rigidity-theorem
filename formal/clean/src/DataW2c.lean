import AnchorW2b
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 85000000
set_option maxRecDepth 45000

noncomputable def auxW2c {F : Type} [Field F] (r c : F) :=
    c^6*r^3+64*c^5*r^4+34*c^5*r^3+384*c^4*r^4
    -77*c^4*r^3-77*c^4*r^2+608*c^3*r^4-1390*c^3*r^3
    -286*c^3*r^2+96*c^2*r^4-2716*c^2*r^3+1020*c^2*r^2
    +136*c^2*r+4*c*r^4-40*c*r^3+4076*c*r^2
    +184*c*r+16*r^3-416*r^2-2896*r
    -800

noncomputable def recipW2c {F : Type} [Field F] (r c : F) :=
    16*c^6*r^3-416*c^6*r^2-2896*c^6*r-800*c^6
    +4*c^5*r^4-40*c^5*r^3+4076*c^5*r^2+184*c^5*r
    +96*c^4*r^4-2716*c^4*r^3+1020*c^4*r^2+136*c^4*r
    +608*c^3*r^4-1390*c^3*r^3-286*c^3*r^2+384*c^2*r^4
    -77*c^2*r^3-77*c^2*r^2+64*c*r^4+34*c*r^3
    +r^3

noncomputable def testW2c {F : Type} [Field F] (r c : F) :=
    48*c^9*r^6-6*c^9*r^5+4096*c^8*r^7+2992*c^8*r^6
    -126*c^8*r^5+36864*c^7*r^7-4*c^7*r^6-14806*c^7*r^5
    -306*c^7*r^4+113664*c^6*r^7-154744*c^6*r^6-91684*c^6*r^5
    +16584*c^6*r^4+129024*c^5*r^7-637148*c^5*r^6+2974*c^5*r^5
    +182692*c^5*r^4-2078*c^5*r^3+28416*c^4*r^7-776652*c^4*r^6
    +974304*c^4*r^5+527960*c^4*r^4-67252*c^4*r^3+2304*c^3*r^7
    -82060*c^3*r^6+1561864*c^3*r^5-56332*c^3*r^4-474056*c^3*r^3
    -8936*c^3*r^2+64*c^2*r^7+800*c^2*r^6-89816*c^2*r^5
    -1280096*c^2*r^4-735048*c^2*r^3+103328*c^2*r^2+216*c*r^6
    -17224*c*r^5+336312*c*r^4+353928*c*r^3+460720*c*r^2
    +10880*c*r-160*r^5+1760*r^4-164640*r^3
    +155680*r^2+7360*r

noncomputable def rateW2c {F : Type} [Field F] (r c e : F) :=
    6*c^7*r^4+6*c^7*r^3+512*c^6*r^5+716*c^6*r^4
    +204*c^6*r^3+6*c^5*e*r^3+3072*c^5*r^5+2610*c^5*r^4
    -770*c^5*r^3-308*c^5*r^2+320*c^4*e*r^4+170*c^4*e*r^3
    +4864*c^4*r^5-3476*c^4*r^4-9484*c^4*r^3-1144*c^4*r^2
    +1536*c^3*e*r^4-308*c^3*e*r^3-308*c^3*e*r^2+768*c^3*r^5
    -15528*c^3*r^4-12216*c^3*r^3+4352*c^3*r^2+272*c^3*r
    +1824*c^2*e*r^4-4170*c^2*e*r^3-858*c^2*e*r^2+32*c^2*r^5
    -208*c^2*r^4+16064*c^2*r^3+16672*c^2*r^2+368*c^2*r
    +192*c*e*r^4-5432*c*e*r^3+2040*c*e*r^2+272*c*e*r
    +96*c*r^4-1568*c*r^3-7456*c*r^2-5792*c*r
    +4*e*r^4-40*e*r^3+4076*e*r^2+184*e*r

noncomputable def slopeW2c {F : Type} [Field F] (r c : F) :=
    8*c^2*r+24*c*r-23*c+2*r
    -66

noncomputable def baseW2c {F : Type} [Field F] (r c : F) :=
    16*c^4*r^3+7*c^4*r^2+48*c^3*r^3-37*c^3*r^2
    -23*c^3*r+4*c^2*r^3-160*c^2*r^2-38*c^2*r
    +6*c*r^2+42*c*r-40*r+40

noncomputable def linW2c {F : Type} [Field F] (r c : F) :=
    4*c^2*r^2+2*c^2*r+c*r+16*r

noncomputable def freeW2c {F : Type} [Field F] (r c : F) :=
    4*c^4*r^4+4*c^4*r^3+c^4*r^2+3*c^3*r^3
    +c^3*r^2+36*c^2*r^3+14*c^2*r^2+2*c*r^3
    -18*c*r^2+8*r^2-8*r

end QSR.Integration.Ord.AxisField.Lower
