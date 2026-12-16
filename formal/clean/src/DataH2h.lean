import Base2h
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 180000000
set_option maxRecDepth 85000

noncomputable def H2h {F : Type} [CommRing F] (p t : F) : F :=
    -4*p^4*t
    +48*p^4
    +4*p^3*t
    -48*p^3
    -p^2*t^3
    +120*p^2*t
    -576*p^2
    +11*p*t^3
    -228*p*t^2
    +1168*p*t
    -192*p
    -t^4
    +24*t^3
    -96*t^2
    -640*t
    +768

noncomputable def Hrev2h {F : Type} [CommRing F] (p t : F) : F :=
    48*p^4*t^4
    -4*p^4*t^3
    -48*p^3*t^4
    +4*p^3*t^3
    -576*p^2*t^4
    +120*p^2*t^3
    -p^2*t
    -192*p*t^4
    +1168*p*t^3
    -228*p*t^2
    +11*p*t
    +768*t^4
    -640*t^3
    -96*t^2
    +24*t
    -1

noncomputable def HA2h {F : Type} [CommRing F] (p t : F) : F :=
    16*p^5
    -8*p^4*t
    +16*p^4
    +12*p^3*t^2
    +8*p^3*t
    -512*p^3
    -6*p^2*t^3
    -108*p^2*t^2
    +2064*p^2*t
    -5632*p^2
    +82*p*t^3
    -1464*p*t^2
    +6752*p*t
    -6784*p
    -8*t^4
    +176*t^3
    -960*t^2
    +256*t
    +5120

noncomputable def HN2h {F : Type} [CommRing F] (p t : F) : F :=
    16*p^7
    -56*p^6*t
    +368*p^6
    +44*p^5*t^2
    -336*p^5*t
    +576*p^5
    -22*p^4*t^3
    -112*p^4*t^2
    +2688*p^4*t
    -6656*p^4
    +14*p^3*t^4
    +156*p^3*t^3
    -4120*p^3*t^2
    +14752*p^3*t
    -2176*p^3
    -171*p^2*t^4
    +3288*p^2*t^3
    -15392*p^2*t^2
    +1920*p^2*t
    +52992*p^2
    +14*p*t^5
    -256*p*t^4
    -968*p*t^3
    +30304*p*t^2
    -108672*p*t
    +42496*p
    -5*t^5
    +272*t^4
    -3552*t^3
    +9472*t^2
    +29440*t
    -40960

noncomputable def HL2h {F : Type} [CommRing F] (p t : F) : F :=
    -16*p^8
    +56*p^7*t
    -400*p^7
    +12*p^6*t^2
    -640*p^6*t
    +3296*p^6
    +22*p^5*t^3
    +144*p^5*t^2
    -2784*p^5*t
    +6656*p^5
    +8*p^4*t^4
    -440*p^4*t^3
    +3960*p^4*t^2
    -5920*p^4*t
    -24832*p^4
    -11*p^3*t^4
    +2352*p^3*t^3
    -32016*p^3*t^2
    +115136*p^3*t
    -73984*p^3
    -662*p^2*t^4
    +12944*p^2*t^3
    -72000*p^2*t^2
    +141312*p^2*t
    -97792*p^2
    +133*p*t^5
    -3964*p*t^4
    +37904*p*t^3
    -135360*p*t^2
    +126464*p*t
    -34816*p
    -8*t^6
    +304*t^5
    -3552*t^4
    +11136*t^3
    +23040*t^2
    -83968*t
    +81920

noncomputable def Hd2h {F : Type} [CommRing F] (p t m e : F) : F :=
    16*e*p^5
    -8*e*p^4*t
    +16*e*p^4
    +12*e*p^3*t^2
    +8*e*p^3*t
    -512*e*p^3
    -6*e*p^2*t^3
    -108*e*p^2*t^2
    +2064*e*p^2*t
    -5632*e*p^2
    +82*e*p*t^3
    -1464*e*p*t^2
    +6752*e*p*t
    -6784*e*p
    -8*e*t^4
    +176*e*t^3
    -960*e*t^2
    +256*e*t
    +5120*e
    -8*m*p^5
    +8*m*p^4*t
    -8*m*p^4
    -6*m*p^3*t^2
    -8*m*p^3*t
    +256*m*p^3
    +6*m*p^2*t^3
    +54*m*p^2*t^2
    -1152*m*p^2*t
    +2816*m*p^2
    -74*m*p*t^3
    +1188*m*p*t^2
    -4544*m*p*t
    +3392*m*p
    +8*m*t^4
    -160*m*t^3
    +672*m*t^2
    +512*m*t
    -2560*m
    +24*p^5*t
    -192*p^5
    +12*p^4*t
    -240*p^4
    +8*p^3*t^3
    -16*p^3*t^2
    -312*p^3*t
    +1440*p^3
    -73*p^2*t^3
    +1152*p^2*t^2
    -4128*p^2*t
    +2496*p^2
    +6*p*t^4
    -166*p*t^3
    +1080*p*t^2
    -2208*p*t
    +384*p
    +11*t^4
    -228*t^3
    +1168*t^2
    -192*t

noncomputable def Hdd2h {F : Type} [CommRing F] (p t m e : F) : F :=
    32*e^2*p^5
    -112*e^2*p^4*t
    +32*e^2*p^4
    +120*e^2*p^3*t^2
    +688*e^2*p^3*t
    -8320*e^2*p^3
    -36*e^2*p^2*t^3
    -1272*e^2*p^2*t^2
    +17568*e^2*p^2*t
    -43520*e^2*p^2
    +620*e^2*p*t^3
    -9936*e^2*p*t^2
    +44608*e^2*p*t
    -55040*e^2*p
    -64*e^2*t^4
    +1312*e^2*t^3
    -8064*e^2*t^2
    +15872*e^2*t
    -2048*e^2
    -64*e*m*p^5
    +136*e*m*p^4*t
    -64*e*m*p^4
    -192*e*m*p^3*t^2
    -712*e*m*p^3*t
    +9344*e*m*p^3
    +78*e*m*p^2*t^3
    +1920*e*m*p^2*t^2
    -25584*e*m*p^2*t
    +54784*e*m*p^2
    -1210*e*m*p*t^3
    +17808*e*m*p*t^2
    -69280*e*m*p*t
    +68608*e*m*p
    +136*e*m*t^4
    -2576*e*m*t^3
    +13440*e*m*t^2
    -18176*e*m*t
    -8192*e*m
    -192*e*p^6
    +112*e*p^5*t
    -448*e*p^5
    -192*e*p^4*t^2
    +224*e*p^4*t
    +3104*e*p^4
    +108*e*p^3*t^3
    +1296*e*p^3*t^2
    -20112*e*p^3*t
    +37952*e*p^3
    -1208*e*p^2*t^3
    +18288*e*p^2*t^2
    -70336*e*p^2*t
    +66688*e*p^2
    +116*e*p*t^4
    -2956*e*p*t^3
    +20352*e*p*t^2
    -41792*e*p*t
    +13312*e*p
    +154*e*t^4
    -2832*e*t^3
    +14976*e*t^2
    -25344*e*t
    +11776*e
    +24*m^2*p^5
    -48*m^2*p^4*t
    +24*m^2*p^4
    +66*m^2*p^3*t^2
    +192*m^2*p^3*t
    -2592*m^2*p^3
    -42*m^2*p^2*t^3
    -642*m^2*p^2*t^2
    +8640*m^2*p^2*t
    -16512*m^2*p^2
    +582*m^2*p*t^3
    -7788*m^2*p*t^2
    +25824*m^2*p*t
    -20544*m^2*p
    -72*m^2*t^4
    +1248*m^2*t^3
    -5280*m^2*t^2
    +3840*m^2*t
    +4608*m^2
    +96*m*p^6
    -104*m*p^5*t
    +224*m*p^5
    +96*m*p^4*t^2
    -128*m*p^4*t
    -1552*m*p^4
    -102*m*p^3*t^3
    -600*m*p^3*t^2
    +10864*m*p^3*t
    -18976*m*p^3
    +1048*m*p^2*t^3
    -13740*m*p^2*t^2
    +43040*m*p^2*t
    -33344*m*p^2
    -108*m*p*t^4
    +2408*m*p*t^3
    -13344*m*p*t^2
    +21824*m*p*t
    -6656*m*p
    -146*m*t^4
    +2412*m*t^3
    -10608*m*t^2
    +14144*m*t
    -5888*m
    -168*p^6*t
    +960*p^6
    -312*p^5*t
    +2880*p^5
    -72*p^4*t^3
    +232*p^4*t^2
    +504*p^4*t
    -2400*p^4
    +536*p^3*t^3
    -6768*p^3*t^2
    +17424*p^3*t
    -13632*p^3
    -30*p^2*t^4
    +1406*p^2*t^3
    -10944*p^2*t^2
    +27456*p^2*t
    -10368*p^2
    -246*p*t^4
    +4004*p*t^3
    -15088*p*t^2
    +9792*p*t
    -768*p
    +6*t^5
    -166*t^4
    +1080*t^3
    -2208*t^2
    +384*t

theorem Hrev_eq2h {F : Type} [Field F] {p t : F} (nz : t≠0) (b : H2h p t=0) :
    Hrev2h p t⁻¹=0 := by
  unfold Hrev2h
  unfold H2h at b
  let x := t⁻¹
  have inv : t*x-1=0 := sub_eq_zero.mpr (mul_inv_cancel₀ nz)
  linear_combination x^4*b + (4*p^4*x^3
    -4*p^3*x^3
    +p^2*t^2*x^3
    +p^2*t*x^2
    -120*p^2*x^3
    +p^2*x
    -11*p*t^2*x^3
    +228*p*t*x^3
    -11*p*t*x^2
    -1168*p*x^3
    +228*p*x^2
    -11*p*x
    +t^3*x^3
    -24*t^2*x^3
    +t^2*x^2
    +96*t*x^3
    -24*t*x^2
    +t*x
    +640*x^3
    +96*x^2
    -24*x
    +1)*inv

theorem Heq2h {F : Type} [Field F] {p t m e : F}
    (f : obs2h p t m e=0) (d : Hd2h p t m e=0) :
    HN2h p t*m+HL2h p t=0 := by
  unfold obs2h at f
  unfold Hd2h at d
  unfold HN2h HL2h
  linear_combination (16*p^5
    -8*p^4*t
    +16*p^4
    +12*p^3*t^2
    +8*p^3*t
    -512*p^3
    -6*p^2*t^3
    -108*p^2*t^2
    +2064*p^2*t
    -5632*p^2
    +82*p*t^3
    -1464*p*t^2
    +6752*p*t
    -6784*p
    -8*t^4
    +176*t^3
    -960*t^2
    +256*t
    +5120)*f-(2*m*p
    -m*t
    +4*m
    -2*p^2
    -p*t
    +16*p
    -32)*d

end QSR.Integration.Ord.AxisField.Lower
