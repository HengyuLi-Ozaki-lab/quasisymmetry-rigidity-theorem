import Velocity2h
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 180000000
set_option maxRecDepth 85000

theorem quartic_eq2h {F : Type} [Field F] {p t m e : F}
    (f : obs2h p t m e=0) (d : first2h p t m e=0) : quartic2h p t m=0 := by
  unfold obs2h at f
  unfold first2h at d
  unfold quartic2h C2h q3_2h q2_2h q1_2h q0_2h
  linear_combination (2*m*p
    -m*t
    +4*m
    -2*p^2
    -p*t
    +16*p
    -32)^2*d-(24*e*m*p^3
    -16*e*m*p^2*t
    +16*e*m*p^2
    +2*e*m*p*t^2
    +8*e*m*p*t
    +64*e*m*p
    -64*e*m*t
    +256*e*m
    -24*e*p^4
    -8*e*p^3*t
    +224*e*p^3
    +2*e*p^2*t^2
    -16*e*p^2*t
    -768*e*p^2
    +1536*e*p
    -2048*e
    -28*m^2*p^3
    +18*m^2*p^2*t
    +24*m^2*p^2
    -4*m^2*p*t^2
    -16*m^2*p*t
    +2*m^2*t^2
    +40*m^2*t
    -320*m^2
    +36*m*p^4
    +8*m*p^3*t
    -248*m*p^3
    -9*m*p^2*t^2
    +16*m*p^2*t
    +1392*m*p^2
    +16*m*p*t^2
    -192*m*p*t
    -2112*m*p
    -m*t^3
    +4*m*t^2
    -96*m*t
    +3200*m
    -8*p^5
    -18*p^4*t
    +168*p^4
    -3*p^3*t^2
    +136*p^3*t
    -784*p^3
    -16*p^2*t^2
    -184*p^2*t
    +1856*p^2
    +p*t^3
    +320*p*t
    -3072*p
    -96*t^2
    +1024*t
    -2048)*f

theorem independent_bad2h {F : Type} [Field F] [CharZero F] {m e : F}
    (f : obs2h 1 1 m e=0) (d : first2h 1 1 m e=0) (dd : second2h 1 1 m e=0) :
    False := by
  have k := quartic_eq2h f d
  unfold quartic2h C2h q3_2h q2_2h q1_2h q0_2h at k
  unfold obs2h at f
  unfold second2h at dd
  have z : 3180*m^6
    -37156*m^5
    +166840*m^4
    -524604*m^3
    +1665302*m^2
    -3308306*m
    +2446344=0 := by
    linear_combination (5*m
    -19)^3*dd-(500*e^2*m^2
    -3800*e^2*m
    +7220*e^2
    -3900*e*m^3
    +32550*e*m^2
    -77004*e*m
    +36594*e
    +2590*m^4
    -22638*m^3
    +39892*m^2
    +78780*m
    -169184)*f
  apply (show (80737269864608794720805550:F) ≠ 0 by norm_num)
  linear_combination (15316266443123898119460*m^5
    -153996219932163047111122*m^4
    +551942544569117309957408*m^3
    -1621951254396743182450280*m^2
    +5365606146311267743396864*m
    -7146568164788870292736893)*k+(1531626644312389811946*m^3
    -5913169670456295360141*m^2
    -29410488906691897141140*m
    +87374805939280106480106)*z

end QSR.Integration.Ord.AxisField.Lower
