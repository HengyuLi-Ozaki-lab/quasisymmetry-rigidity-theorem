import DataC2h
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 180000000
set_option maxRecDepth 85000

noncomputable def first2h {F : Type} [CommRing F] (p t m e : F) : F :=
    12*e^2*p^2
    -2*e^2*p*t
    -16*e^2*p
    +64*e^2
    -20*e*m*p^2
    +6*e*m*p*t
    +48*e*m*p
    -2*e*m*t
    -112*e*m
    +10*e*p^3
    +3*e*p^2*t
    -12*e*p^2
    -8*e*p*t
    +96*e*p
    +e*t^2
    +32*e
    +9*m^2*p^2
    -4*m^2*p*t
    -24*m^2*p
    +5*m^2*t
    +24*m^2
    -10*m*p^3
    +6*m*p^2
    -8*m*p*t
    -12*m*p
    -30*m*t
    +16*m
    +3*p^4
    +6*p^3
    +12*p^2*t
    -12*p^2
    -4*p*t^2
    +42*p*t
    -24*p
    -5*t^2
    +12*t

noncomputable def second2h {F : Type} [CommRing F] (p t m e : F) : F :=
    8*e^3*p^2
    -4*e^3*p*t
    +16*e^3*p
    -52*e^2*m*p^2
    +20*e^2*m*p*t
    -16*e^2*m*p
    -4*e^2*m*t
    -112*e^2*m
    -76*e^2*p^3
    +24*e^2*p^2*t
    +120*e^2*p^2
    -8*e^2*p*t
    -192*e^2*p
    +2*e^2*t^2
    -32*e^2*t
    +256*e^2
    +68*e*m^2*p^2
    -32*e*m^2*p*t
    -64*e*m^2*p
    +18*e*m^2*t
    +176*e*m^2
    +92*e*m*p^3
    -49*e*m*p^2*t
    -152*e*m*p^2
    +10*e*m*p*t
    +360*e*m*p
    +e*m*t^2
    -12*e*m*t
    -240*e*m
    -50*e*p^4
    -12*e*p^3*t
    -52*e*p^3
    +88*e*p^2*t
    -360*e*p^2
    -14*e*p*t^2
    +104*e*p*t
    -352*e*p
    -26*e*t^2
    +200*e*t
    -32*e
    -26*m^3*p^2
    +16*m^3*p*t
    +42*m^3*p
    -20*m^3*t
    -28*m^3
    -26*m^2*p^3
    +20*m^2*p^2*t
    +50*m^2*p^2
    +14*m^2*p*t
    -176*m^2*p
    -4*m^2*t^2
    +86*m^2*t
    -40*m^2
    +40*m*p^4
    +46*m*p^3
    -38*m*p^2*t
    +144*m*p^2
    +16*m*p*t^2
    -34*m*p*t
    +176*m*p
    +12*m*t^2
    -136*m*t
    +80*m
    -12*p^5
    -42*p^4
    -36*p^3*t
    -12*p^3
    +20*p^2*t^2
    -156*p^2*t
    +72*p^2
    +52*p*t^2
    -132*p*t
    +48*p
    -4*t^3
    +42*t^2
    -24*t

noncomputable def q0_2h {F : Type} [CommRing F] (p t : F) : F :=
    4*p^8
    -6*p^7*t
    +72*p^6*t
    +32*p^6
    -60*p^5*t^2
    +96*p^5*t
    -128*p^5
    +268*p^4*t^2
    +384*p^4*t
    -2496*p^4
    -p^3*t^4
    -114*p^3*t^3
    +416*p^3*t^2
    +864*p^3*t
    -2560*p^3
    +16*p^2*t^4
    -168*p^2*t^3
    +1536*p^2*t^2
    -14208*p^2*t
    +19456*p^2
    -p*t^5
    +16*p*t^4
    -1136*p*t^3
    +16256*p*t^2
    -46080*p*t
    +49152*p
    +96*t^4
    -2560*t^3
    +14848*t^2
    -36864*t
    +32768

noncomputable def q1_2h {F : Type} [CommRing F] (p t : F) : F :=
    -12*p^7
    +4*p^6*t
    +96*p^6
    -7*p^5*t^2
    -144*p^5*t
    +384*p^5
    +76*p^4*t^2
    +288*p^4*t
    -384*p^4
    -34*p^3*t^3
    -372*p^3*t^2
    +3040*p^3*t
    -3264*p^3
    +p^2*t^4
    +176*p^2*t^3
    -2192*p^2*t^2
    +5760*p^2*t
    -10752*p^2
    -33*p*t^4
    +440*p*t^3
    -2032*p*t^2
    +11520*p*t
    -23040*p
    +t^5
    -20*t^4
    +48*t^3
    -4032*t^2
    +14848*t
    -18432

noncomputable def q2_2h {F : Type} [CommRing F] (p t : F) : F :=
    20*p^6
    -96*p^5
    +5*p^4*t^2
    +108*p^4*t
    -96*p^4
    -p^3*t^3
    -98*p^3*t^2
    +264*p^3*t
    +1952*p^3
    +16*p^2*t^3
    +120*p^2*t^2
    -2016*p^2*t
    +3264*p^2
    -p*t^4
    -44*p*t^3
    +352*p*t^2
    +1728*p*t
    -1920*p
    -5*t^4
    +140*t^3
    -2224*t^2
    +6720*t
    -4096

noncomputable def q3_2h {F : Type} [CommRing F] (p t : F) : F :=
    -20*p^5
    +8*p^4*t
    -16*p^4
    -p^3*t^2
    -20*p^3*t
    -96*p^3
    +p^2*t^3
    +52*p^2*t^2
    -456*p^2*t
    -64*p^2
    -7*p*t^3
    +76*p*t^2
    +112*p*t
    +1984*p
    +t^4
    -40*t^3
    +584*t^2
    -3424*t
    +3072

noncomputable def quartic2h {F : Type} [CommRing F] (p t m : F) :=
  C2h p t*m^4+q3_2h p t*m^3+q2_2h p t*m^2+q1_2h p t*m+q0_2h p t

noncomputable def rev2h {F : Type} [CommRing F] (p t m : F) :=
  C2h p t+q3_2h p t*m+q2_2h p t*m^2+q1_2h p t*m^3+q0_2h p t*m^4

theorem rev_eq2h {F : Type} [Field F] {p t m : F} (nz : m≠0) (k : quartic2h p t m=0) :
    rev2h p t m⁻¹=0 := by
  unfold rev2h
  unfold quartic2h at k
  have ic : m*m⁻¹-1=0 := sub_eq_zero.mpr (mul_inv_cancel₀ nz)
  linear_combination m⁻¹^4*k - (C2h p t*(m^3*m⁻¹^3 + m^2*m⁻¹^2 + m*m⁻¹+1)
    +q3_2h p t*m⁻¹*(m^2*m⁻¹^2+m*m⁻¹+1) +q2_2h p t*m⁻¹^2*(m*m⁻¹+1)
    +q1_2h p t*m⁻¹^3)*ic


end QSR.Integration.Ord.AxisField.Lower
