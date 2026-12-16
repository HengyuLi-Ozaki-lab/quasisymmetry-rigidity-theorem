import Base2h
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 180000000
set_option maxRecDepth 85000

noncomputable def C2h {F : Type} [CommRing F] (p t : F) : F :=
    8*p^4
    -6*p^3*t
    +16*p^3
    +3*p^2*t^2
    -24*p^2*t
    -96*p^2
    -2*p*t^2
    +120*p*t
    -320*p
    +3*t^3
    -52*t^2
    +288*t
    -256

noncomputable def Crev2h {F : Type} [CommRing F] (p t : F) : F :=
    8*p^4*t^3
    +16*p^3*t^3
    -6*p^3*t^2
    -96*p^2*t^3
    -24*p^2*t^2
    +3*p^2*t
    -320*p*t^3
    +120*p*t^2
    -2*p*t
    -256*t^3
    +288*t^2
    -52*t
    +3

noncomputable def CA2h {F : Type} [CommRing F] (p t : F) : F :=
    24*p^4
    -36*p^3*t
    +144*p^3
    +12*p^2*t^2
    -80*p^2*t
    -288*p^2
    -44*p*t^2
    +688*p*t
    -2112*p
    +18*t^3
    -280*t^2
    +1408*t
    -2304

noncomputable def CN2h {F : Type} [CommRing F] (p t : F) : F :=
    88*p^6
    -128*p^5*t
    +448*p^5
    +90*p^4*t^2
    -640*p^4*t
    -512*p^4
    -30*p^3*t^3
    +304*p^3*t^2
    +1008*p^3*t
    -4480*p^3
    +54*p^2*t^3
    -1424*p^2*t^2
    +6848*p^2*t
    +128*p^2
    -30*p*t^4
    +480*p*t^3
    -2144*p*t^2
    -5312*p*t
    +18944*p
    +34*t^4
    -864*t^3
    +7584*t^2
    -23808*t
    +18432

noncomputable def CL2h {F : Type} [CommRing F] (p t : F) : F :=
    -88*p^7
    +64*p^6*t
    +144*p^6
    -18*p^5*t^2
    -304*p^5*t
    +1536*p^5
    -18*p^4*t^3
    +660*p^4*t^2
    -4224*p^4*t
    +512*p^4
    -158*p^3*t^3
    +1400*p^3*t^2
    +3584*p^3*t
    -5760*p^3
    +300*p^2*t^3
    -6816*p^2*t^2
    +31360*p^2*t
    -17664*p^2
    -136*p*t^4
    +2776*p*t^3
    -21216*p*t^2
    +46080*p*t
    -40960*p
    +18*t^5
    -568*t^4
    +6112*t^3
    -25472*t^2
    +49152*t
    -36864

noncomputable def Cd2h {F : Type} [CommRing F] (p t m e : F) : F :=
    24*e*p^4
    -36*e*p^3*t
    +144*e*p^3
    +12*e*p^2*t^2
    -80*e*p^2*t
    -288*e*p^2
    -44*e*p*t^2
    +688*e*p*t
    -2112*e*p
    +18*e*t^3
    -280*e*t^2
    +1408*e*t
    -2304*e
    -12*m*p^4
    +24*m*p^3*t
    -72*m*p^3
    -12*m*p^2*t^2
    +64*m*p^2*t
    +144*m*p^2
    +26*m*p*t^2
    -464*m*p*t
    +1056*m*p
    -18*m*t^3
    +244*m*t^2
    -992*m*t
    +1152*m
    -32*p^5
    +30*p^4*t
    -112*p^4
    -18*p^3*t^2
    +164*p^3*t
    +96*p^3
    -20*p^2*t^2
    -216*p^2*t
    +704*p^2
    -12*p*t^3
    +164*p*t^2
    -1008*p*t
    +640*p
    -2*t^3
    +120*t^2
    -320*t

noncomputable def Cdd2h {F : Type} [CommRing F] (p t m e : F) : F :=
    144*e^2*p^4
    -168*e^2*p^3*t
    +608*e^2*p^3
    +48*e^2*p^2*t^2
    -2112*e^2*p^2
    -392*e^2*p*t^2
    +4320*e^2*p*t
    -11136*e^2*p
    +108*e^2*t^3
    -1552*e^2*t^2
    +7296*e^2*t
    -11264*e^2
    -192*e*m*p^4
    +300*e*m*p^3*t
    -896*e*m*p^3
    -108*e*m*p^2*t^2
    +272*e*m*p^2*t
    +2688*e*m*p^2
    +648*e*m*p*t^2
    -6832*e*m*p*t
    +15360*e*m*p
    -234*e*m*t^3
    +3024*e*m*t^2
    -12352*e*m*t
    +15872*e*m
    -240*e*p^5
    +432*e*p^4*t
    -1616*e*p^4
    -168*e*p^3*t^2
    +1464*e*p^3*t
    -160*e*p^3
    +204*e*p^2*t^2
    -3824*e*p^2*t
    +10560*e*p^2
    -192*e*p*t^3
    +2416*e*p*t^2
    -10976*e*p*t
    +11648*e*p
    -20*e*t^3
    +656*e*t^2
    -1856*e*t
    -2048*e
    +60*m^2*p^4
    -120*m^2*p^3*t
    +296*m^2*p^3
    +60*m^2*p^2*t^2
    -184*m^2*p^2*t
    -816*m^2*p^2
    -238*m^2*p*t^2
    +2576*m^2*p*t
    -4896*m^2*p
    +126*m^2*t^3
    -1436*m^2*t^2
    +4928*m^2*t
    -5120*m^2
    +120*m*p^5
    -276*m*p^4*t
    +808*m*p^4
    +156*m*p^3*t^2
    -1016*m*p^3*t
    +80*m*p^3
    -52*m*p^2*t^2
    +2440*m*p^2*t
    -5280*m*p^2
    +174*m*p*t^3
    -1904*m*p*t^2
    +7072*m*p*t
    -5824*m*p
    +2*m*t^3
    -480*m*t^2
    +672*m*t
    +1024*m
    +160*p^6
    -180*p^5*t
    +768*p^5
    +126*p^4*t^2
    -1220*p^4*t
    +608*p^4
    +348*p^3*t^2
    -568*p^3*t
    -1984*p^3
    +30*p^2*t^3
    -248*p^2*t^2
    +4176*p^2*t
    -3456*p^2
    -4*p*t^3
    -1240*p*t^2
    +4064*p*t
    -1280*p
    -12*t^4
    +164*t^3
    -1008*t^2
    +640*t

theorem Crev_eq2h {F : Type} [Field F] {p t : F} (nz : t≠0) (b : C2h p t=0) :
    Crev2h p t⁻¹=0 := by
  unfold Crev2h
  unfold C2h at b
  let x := t⁻¹
  have inv : t*x-1=0 := sub_eq_zero.mpr (mul_inv_cancel₀ nz)
  linear_combination x^3*b + (6*p^3*x^2
    -3*p^2*t*x^2
    +24*p^2*x^2
    -3*p^2*x
    +2*p*t*x^2
    -120*p*x^2
    +2*p*x
    -3*t^2*x^2
    +52*t*x^2
    -3*t*x
    -288*x^2
    +52*x
    -3)*inv

theorem Ceq2h {F : Type} [Field F] {p t m e : F}
    (f : obs2h p t m e=0) (d : Cd2h p t m e=0) :
    CN2h p t*m+CL2h p t=0 := by
  unfold obs2h at f
  unfold Cd2h at d
  unfold CN2h CL2h
  linear_combination (24*p^4
    -36*p^3*t
    +144*p^3
    +12*p^2*t^2
    -80*p^2*t
    -288*p^2
    -44*p*t^2
    +688*p*t
    -2112*p
    +18*t^3
    -280*t^2
    +1408*t
    -2304)*f-(2*m*p
    -m*t
    +4*m
    -2*p^2
    -p*t
    +16*p
    -32)*d

end QSR.Integration.Ord.AxisField.Lower
