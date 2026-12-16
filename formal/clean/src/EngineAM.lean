import Spin0AM
import Spin1AM
import Spin2AM
import Spin3AM
import SolveVAM
import SolveAAM
import SolveHAM
import SolveRAM
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.CrossAM
open CrossAF QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 600000000
set_option maxRecDepth 160000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {η ρ : K} {co : ConstantsIn O}


theorem engine (co : ConstantsIn O) (g : Tangent69 h O η)
    {u z A R D H F G U V J : ResidueField O} (hz : u^2 - z^2/2 + 1=0) (nz : z≠0) (nv : z-2*u≠0)
    (du : Pair74 h O η 1 u (-2*u^3 + u^2*z - 2*u + z))
    (dz : Pair74 h O η 1 z (-2*u^2*z + u*z^2))
    (dA : Pair74 h O η ρ A (-2*A*u^2 + A*u*z + D + H*u))
    (dR : Pair74 h O η ρ R (4*A*u*z - 2*A*z^2 - 4*A + 2*H*z - 4*R*u^2 + 2*R*u*z))
    (dD : Pair74 h O η ρ D (-4*A*u^2 + 4*A*u*z - A*z^2 - 6*D*u^2 + 3*D*u*z + F - 6*H*u + 2*H*z))
    (dH : Pair74 h O η ρ H (-8*A*u^3 + 8*A*u^2*z - 2*A*u*z^2 - 4*A*u + 2*A*z + G - 10*H*u^2 + 5*H*u*z + 2*H))
    (dU : Pair74 h O η ρ U (-4*U*u^2 + 2*U*u*z + 2*U))
    (dV : Pair74 h O η ρ V (-2*V*u^2 + V*u*z))
    (dJ : Pair74 h O η ρ J (-2*J*u^2 + J*u*z))
    (r0 : -2*A*u*z + 2*A*z^2 - 6*A + D + H*u - U*u*z/4 + U*z^2/4 - U/2 - 8*V*u*z + 29*V*z^2/4 - 12*V=0)
    (r1 : 7*A*u*z^2 - 12*A*u - 4*A*z^3 + 8*A*z + D*z + F*u - G + H*u*z - H*z^2 + 7*U*u*z^2/4 - 3*U*u - U*z^3 + 3*U*z + 55*V*u*z^2/2 - 24*V*u - 71*V*z^3/4 + 28*V*z=0)
    (r2 : 123*A*u*z^3 - 96*A*u*z - 96*A*z^4 + 186*A*z^2 + 90*A - 3*D*u*z + 21*D*z^2 - 91*D - 3*F*u*z - 3*F*z^2 + 20*F + 20*G*u + 3*G*z - 24*H*u*z^2 - 91*H*u + 15*H*z^3 + 3*H*z - 3*J*u*z^4/4 + 3*J*z^5/4 - 9*J*z^3/2 + 3*R*u*z^3/2 - 3*R*z^4/2 + 9*R*z^2 + 27*U*u*z^3/2 - 163*U*u*z/4 - 45*U*z^4/4 + 57*U*z^2 - 137*U/2 + 2089*V*u*z^3/4 - 284*V*u*z - 1599*V*z^4/4 + 2693*V*z^2/4 + 180*V=0)
    : V=0 ∧ (U=0 → J=0 → A=0 ∧ R=0 ∧ D=0 ∧ H=0 ∧ F=0 ∧ G=0) := by
  letI : CharZero (ResidueField O) := co.characteristic
  have r3 := spin0 co g hz nz du dz dA dR dD dH dU dV dJ r0
  have r4 := spin1 co g hz nz du dz dA dR dD dH dU dV dJ r2 r1 r3
  have r5 := spin2 co g hz nz du dz dA dR dD dH dU dV dJ r4 r1 r3
  have r6 := spin3 co g hz nz du dz dA dR dD dH dU dV dJ r5 r1 r3
  have ev := solveV hz nz nv r0 r1 r2 r3 r4 r5 r6
  refine ⟨ev,?_⟩
  intro eu ej
  subst U V J
  have h0 : -2*A*u*z + 2*A*z^2 - 6*A + D + H*u=0 := by linear_combination r0
  have h1 : 7*A*u*z^2 - 12*A*u - 4*A*z^3 + 8*A*z + D*z + F*u - G + H*u*z - H*z^2=0 := by linear_combination r1
  have h2 : 123*A*u*z^3 - 96*A*u*z - 96*A*z^4 + 186*A*z^2 + 90*A - 3*D*u*z + 21*D*z^2 - 91*D - 3*F*u*z - 3*F*z^2 + 20*F + 20*G*u + 3*G*z - 24*H*u*z^2 - 91*H*u + 15*H*z^3 + 3*H*z + 3*R*u*z^3/2 - 3*R*z^4/2 + 9*R*z^2=0 := by linear_combination r2
  have h3 : 16*A*u*z^3 - 16*A*u*z - 12*A*z^4 + 27*A*z^2 - 12*A + D*u*z - D*z^2 + F + G*u - 4*H*u*z^2 + 2*H*z^3 - H*z=0 := by linear_combination r3
  have h4 : 555*A*u*z^5 - 2431*A*u*z^3/2 + 536*A*u*z - 399*A*z^6 + 2647*A*z^4/2 - 2563*A*z^2/2 + 330*A + 141*D*u*z^3/2 - 221*D*u*z/2 - 273*D*z^4/4 + 451*D*z^2/2 - 108*D - 11*F*u*z/2 + 19*F*z^2 - 91*F/2 + 29*G*u*z^2/2 - 91*G*u/2 - 13*G*z^3/2 + 11*G*z/2 - 126*H*u*z^4 + 290*H*u*z^2 - 108*H*u + 165*H*z^5/2 - 475*H*z^3/2 + 221*H*z/2 - 9*R*u*z^5 + 51*R*u*z^3/2 + 27*R*z^6/4 - 123*R*z^4/4 + 36*R*z^2=0 := by linear_combination r4
  have h5 : -1152*A*u*z^7 + 8475*A*u*z^5/4 - 501*A*u*z^3/2 - 372*A*u*z + 818*A*z^8 - 18761*A*z^6/8 + 5455*A*z^4/4 + 370*A*z^2 - 216*A - 1859*D*u*z^5/8 + 3417*D*u*z^3/4 - 587*D*u*z + 1441*D*z^6/8 - 1789*D*z^4/2 + 1242*D*z^2 - 432*D + 43*F*u*z^3/2 - 83*F*u*z/2 - 189*F*z^4/8 + 337*F*z^2/4 - 54*F - 21*G*u*z^4 + 265*G*u*z^2/4 - 54*G*u + 55*G*z^5/4 - 95*G*z^3/2 + 83*G*z/2 + 278*H*u*z^6 - 2059*H*u*z^4/2 + 1116*H*u*z^2 - 432*H*u - 194*H*z^7 + 3577*H*z^5/4 - 5143*H*z^3/4 + 587*H*z + 63*R*u*z^7 - 927*R*u*z^5/4 + 399*R*u*z^3/2 - 45*R*z^8 + 216*R*z^6 - 1281*R*z^4/4 + 144*R*z^2=0 := by linear_combination r5
  have h6 : 4160*A*u*z^9 - 69317*A*u*z^7/16 - 47721*A*u*z^5/4 + 29031*A*u*z^3/2 - 2892*A*u*z - 2945*A*z^10 + 24157*A*z^8/4 + 53929*A*z^6/8 - 75017*A*z^4/4 + 8794*A*z^2 - 864*A + 9909*D*u*z^7/8 - 56497*D*u*z^5/8 + 41157*D*u*z^3/4 - 3791*D*u*z - 28637*D*z^8/32 + 48571*D*z^6/8 - 50357*D*z^4/4 + 9099*D*z^2 - 1728*D - 1471*F*u*z^5/16 + 1493*F*u*z^3/4 - 605*F*u*z/2 + 1163*F*z^6/16 - 387*F*z^4 + 2323*F*z^2/4 - 216*F + 139*G*u*z^6/2 - 2613*G*u*z^4/8 + 2035*G*u*z^2/4 - 216*G*u - 97*G*z^7/2 + 4271*G*z^5/16 - 1987*G*z^3/4 + 605*G*z/2 - 1180*H*u*z^8 + 6764*H*u*z^6 - 50321*H*u*z^4/4 + 8595*H*u*z^2 - 1728*H*u + 1665*H*z^9/2 - 11165*H*z^7/2 + 13022*H*z^5 - 49075*H*z^3/4 + 3791*H*z - 540*R*u*z^9 + 2358*R*u*z^7 - 6363*R*u*z^5/2 + 2571*R*u*z^3/2 + 765*R*z^10/2 - 2061*R*z^8 + 30393*R*z^6/8 - 10833*R*z^4/4 + 576*R*z^2=0 := by linear_combination r6
  have zA := solveA hz nz nv h0 h1 h2 h3 h4 h5 h6
  have zR := solveR hz nz nv h0 h1 h2 h3 h4 h5 h6
  have zH := solveH hz nz nv h0 h1 h2 h3 h4 h5 h6
  have zD : D=0 := by
    have o := dA.zero g zA
    simpa only [zA,zH,mul_zero,zero_mul,neg_zero,zero_add,add_zero,sub_zero] using o
  have zF : F=0 := by
    have o := dD.zero g zD
    simpa only [zA,zD,zH,mul_zero,zero_mul,neg_zero,zero_add,add_zero,sub_zero] using o
  have zG : G=0 := by
    have o := dH.zero g zH
    simpa only [zA,zH,mul_zero,zero_mul,neg_zero,zero_add,add_zero,sub_zero] using o
  exact ⟨zA,zR,zD,zH,zF,zG⟩

end QSR.Integration.Ord.AxisField.Lower.CrossAM
