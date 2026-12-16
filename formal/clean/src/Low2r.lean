import Transfer2q
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 900000000
set_option maxRecDepth 190000
attribute [local instance] czW1f

noncomputable def H32r {F : Type} [CommRing F] (a b l r5 r6 r7 r8 s u t w X Y B z : F) : F :=
    ((((1536*s^2*t^4) * u^6 * z^2 +
    (-384*s^2*t^4) * u^5 * z^3) +
    ((24576*s^2*t^4) * u^5 * z^2 +
    (-4608*s^2*t^4) * u^4 * z^3)) +
    (((-202752*s^2*t^4) * u^4 * z^2 +
    (-384*s^2*t^4) * u^3 * z^4) +
    ((50688*s^2*t^4) * u^3 * z^3 +
    ((331776*s^2*t^4) * u^3 * z^2 +
    (-82944*s^2*t^4) * u^2 * z^3))))

noncomputable def H42r {F : Type} [CommRing F] (a b l r5 r6 r7 r8 s u t w X Y B z : F) : F :=
    (((((384*s^3*t^2) * u^6 * z^3 +
    (-9216*s^2*t^4*w) * u^6 * z^2) +
    ((2304*s^2*t^5) * u^6 * z^1 +
    (-1152*a*l*s*t^4 + 384*a*r5*s*t^4 + 6144*s^3*t^2 + 2112*s^2*t^4*w) * u^5 * z^3)) +
    (((-9216*a*l*s*t^4 - 1344*s^2*t^5 + 11520*s^2*t^4*w) * u^5 * z^2 +
    (-192*s^2*t^4*w) * u^4 * z^4) +
    ((20736*a*l*s*t^4 - 6144*a*r5*s*t^4 - 81408*s^3*t^2 - 48*s^2*t^5 + 6528*s^2*t^4*w) * u^4 * z^3 +
    (12288*X*s^2*t^4 + 30720*Y*s^2*t^4 + 55296*a*l*s*t^4 + 18048*s^2*t^5 + 93696*s^2*t^4*w) * u^4 * z^2))) +
    ((((-33792*s^2*t^5) * u^4 * z^1 +
    (96*s^3*t^2) * u^3 * z^5) +
    ((576*a*l*s*t^4 - 192*a*r5*s*t^4 - 6144*s^3*t^2 + 24*s^2*t^5 + 768*s^2*t^4*w) * u^3 * z^4 +
    (-2688*X*s^2*t^4 + 6144*Y*s^2*t^4 - 92160*a*l*s*t^4 + 26112*a*r5*s*t^4 + 340992*s^3*t^2 - 1248*s^2*t^5 - 103680*s^2*t^4*w) * u^3 * z^3)) +
    (((-6144*X*s^2*t^4 - 258048*Y*s^2*t^4 - 110592*a*l*s*t^4 - 29184*s^2*t^5 - 36864*s^2*t^4*w) * u^3 * z^2 +
    (-36864*s^2*t^5) * u^3 * z^1) +
    ((192*X*s^2*t^4 - 48*s^2*t^5 + 3264*s^2*t^4*w) * u^2 * z^4 +
    ((768*X*s^2*t^4 + 110592*a*l*s*t^4 - 27648*a*r5*s*t^4 - 331776*s^3*t^2 + 768*s^2*t^5 + 205056*s^2*t^4*w) * u^2 * z^3 +
    (-55296*X*s^2*t^4 + 331776*Y*s^2*t^4 + 9216*s^2*t^5 - 829440*s^2*t^4*w) * u^2 * z^2)))))

noncomputable def r32r {F : Type} [CommRing F] (a b l r5 r6 r7 r8 s u t w X Y B z : F) : F :=
    (((-384*s^2*t^4) * u^5 * z^2 +
    (-6144*s^2*t^4) * u^4 * z^2) +
    ((-384*s^2*t^4) * u^3 * z^3 +
    ((50688*s^2*t^4) * u^3 * z^2 +
    (-82944*s^2*t^4) * u^2 * z^2)))

noncomputable def r42r {F : Type} [CommRing F] (a b l r5 r6 r7 r8 s u t w X Y B z : F) : F :=
    (((((6144*s^3*t^2) * u^8 +
    (1536*s^3*t^2) * u^7 * z^1) +
    ((-18432*a*l*s*t^4 + 6144*a*r5*s*t^4 + 122880*s^3*t^2 - 15360*s^2*t^4*w) * u^7 +
    ((384*s^3*t^2) * u^6 * z^2 +
    (-4608*a*l*s*t^4 + 1536*a*r5*s*t^4 + 30720*s^3*t^2 - 3840*s^2*t^4*w) * u^6 * z^1))) +
    (((-1536*B*s^2*t^4 + 331776*a*l*s*t^4 - 110592*a*r5*s*t^4 - 1695744*s^3*t^2 - 2304*s^2*t^5 + 199680*s^2*t^4*w) * u^6 +
    (-1152*a*l*s*t^4 + 384*a*r5*s*t^4 + 7680*s^3*t^2 + 1344*s^2*t^4*w) * u^5 * z^2) +
    ((-384*B*s^2*t^4 + 82944*a*l*s*t^4 - 27648*a*r5*s*t^4 - 423936*s^3*t^2 - 1152*s^2*t^5 + 49920*s^2*t^4*w) * u^5 * z^1 +
    ((-30720*B*s^2*t^4 + 18432*X*s^2*t^4 + 221184*Y*s^2*t^4 - 1253376*a*l*s*t^4 + 417792*a*r5*s*t^4 + 5455872*s^3*t^2 + 49152*s^2*t^5 - 1075200*s^2*t^4*w) * u^5 +
    (384*s^3*t^2 - 192*s^2*t^4*w) * u^4 * z^3)))) +
    ((((23040*a*l*s*t^4 - 6912*a*r5*s*t^4 - 105984*s^3*t^2 + 48*s^2*t^5 + 9600*s^2*t^4*w) * u^4 * z^2 +
    (-7680*B*s^2*t^4 + 4608*X*s^2*t^4 + 55296*Y*s^2*t^4 - 313344*a*l*s*t^4 + 104448*a*r5*s*t^4 + 1363968*s^3*t^2 + 12288*s^2*t^5 - 268800*s^2*t^4*w) * u^4 * z^1) +
    ((202752*B*s^2*t^4 - 12288*X*s^2*t^4 - 1032192*Y*s^2*t^4 + 1327104*a*l*s*t^4 - 442368*a*r5*s*t^4 - 5308416*s^3*t^2 - 138240*s^2*t^5 + 3133440*s^2*t^4*w) * u^4 +
    ((96*s^3*t^2) * u^3 * z^4 +
    (576*a*l*s*t^4 - 192*a*r5*s*t^4 - 6144*s^3*t^2 + 24*s^2*t^5 + 768*s^2*t^4*w) * u^3 * z^3))) +
    (((-384*B*s^2*t^4 - 1920*X*s^2*t^4 + 6144*Y*s^2*t^4 - 92160*a*l*s*t^4 + 26112*a*r5*s*t^4 + 340992*s^3*t^2 - 1440*s^2*t^5 - 90624*s^2*t^4*w) * u^3 * z^2 +
    ((50688*B*s^2*t^4 - 3072*X*s^2*t^4 - 258048*Y*s^2*t^4 + 331776*a*l*s*t^4 - 110592*a*r5*s*t^4 - 1327104*s^3*t^2 - 26112*s^2*t^5 + 783360*s^2*t^4*w) * u^3 * z^1 +
    (-331776*B*s^2*t^4 - 221184*X*s^2*t^4 + 1327104*Y*s^2*t^4 - 3317760*s^2*t^4*w) * u^3)) +
    ((192*X*s^2*t^4 - 48*s^2*t^5 + 3264*s^2*t^4*w) * u^2 * z^3 +
    ((768*X*s^2*t^4 + 110592*a*l*s*t^4 - 27648*a*r5*s*t^4 - 331776*s^3*t^2 + 768*s^2*t^5 + 205056*s^2*t^4*w) * u^2 * z^2 +
    (-82944*B*s^2*t^4 - 55296*X*s^2*t^4 + 331776*Y*s^2*t^4 + 9216*s^2*t^5 - 829440*s^2*t^4*w) * u^2 * z^1)))))

theorem three2r {F : Type} [CommRing F] (a b l r5 r6 r7 r8 s u t w X Y B z : F) :
    H32r a b l r5 r6 r7 r8 s u t w X Y B z = (z-4*u)*r32r a b l r5 r6 r7 r8 s u t w X Y B z := by
  unfold H32r r32r
  ring

theorem four2r {F : Type} [CommRing F] (a b l r5 r6 r7 r8 s u t w X Y B z : F) :
    H42r a b l r5 r6 r7 r8 s u t w X Y B z + B*r32r a b l r5 r6 r7 r8 s u t w X Y B z =
      headOne2q a l r5 s u t w X Y B + (z-4*u)*r42r a b l r5 r6 r7 r8 s u t w X Y B z := by
  unfold H42r r32r r42r headOne2q
  ring

end QSR.Integration.Ord.AxisField.Lower
