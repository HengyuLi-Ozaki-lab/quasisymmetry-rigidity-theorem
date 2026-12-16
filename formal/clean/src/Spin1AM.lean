import MoveAM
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


theorem spin1 (co : ConstantsIn O) (g : Tangent69 h O η)
    {u z A R D H F G U V J : ResidueField O} (hz : u^2 - z^2/2 + 1=0) (nz : z≠0)
    (du : Pair74 h O η 1 u (-2*u^3 + u^2*z - 2*u + z))
    (dz : Pair74 h O η 1 z (-2*u^2*z + u*z^2))
    (dA : Pair74 h O η ρ A (-2*A*u^2 + A*u*z + D + H*u))
    (dR : Pair74 h O η ρ R (4*A*u*z - 2*A*z^2 - 4*A + 2*H*z - 4*R*u^2 + 2*R*u*z))
    (dD : Pair74 h O η ρ D (-4*A*u^2 + 4*A*u*z - A*z^2 - 6*D*u^2 + 3*D*u*z + F - 6*H*u + 2*H*z))
    (dH : Pair74 h O η ρ H (-8*A*u^3 + 8*A*u^2*z - 2*A*u*z^2 - 4*A*u + 2*A*z + G - 10*H*u^2 + 5*H*u*z + 2*H))
    (dU : Pair74 h O η ρ U (-4*U*u^2 + 2*U*u*z + 2*U))
    (dV : Pair74 h O η ρ V (-2*V*u^2 + V*u*z))
    (dJ : Pair74 h O η ρ J (-2*J*u^2 + J*u*z))
    (r2 : 123*A*u*z^3 - 96*A*u*z - 96*A*z^4 + 186*A*z^2 + 90*A - 3*D*u*z + 21*D*z^2 - 91*D - 3*F*u*z - 3*F*z^2 + 20*F + 20*G*u + 3*G*z - 24*H*u*z^2 - 91*H*u + 15*H*z^3 + 3*H*z - 3*J*u*z^4/4 + 3*J*z^5/4 - 9*J*z^3/2 + 3*R*u*z^3/2 - 3*R*z^4/2 + 9*R*z^2 + 27*U*u*z^3/2 - 163*U*u*z/4 - 45*U*z^4/4 + 57*U*z^2 - 137*U/2 + 2089*V*u*z^3/4 - 284*V*u*z - 1599*V*z^4/4 + 2693*V*z^2/4 + 180*V=0)
    (r1 : 7*A*u*z^2 - 12*A*u - 4*A*z^3 + 8*A*z + D*z + F*u - G + H*u*z - H*z^2 + 7*U*u*z^2/4 - 3*U*u - U*z^3 + 3*U*z + 55*V*u*z^2/2 - 24*V*u - 71*V*z^3/4 + 28*V*z=0)
    (r3 : 16*A*u*z^3 - 16*A*u*z - 12*A*z^4 + 27*A*z^2 - 12*A + D*u*z - D*z^2 + F + G*u - 4*H*u*z^2 + 2*H*z^3 - H*z + 2*U*u*z^3 - 3*U*u*z - 3*U*z^4/2 + 17*U*z^2/4 - 3*U + 183*V*u*z^3/4 - 44*V*u*z - 135*V*z^4/4 + 143*V*z^2/2 - 24*V=0)
    : 555*A*u*z^5 - 2431*A*u*z^3/2 + 536*A*u*z - 399*A*z^6 + 2647*A*z^4/2 - 2563*A*z^2/2 + 330*A + 141*D*u*z^3/2 - 221*D*u*z/2 - 273*D*z^4/4 + 451*D*z^2/2 - 108*D - 11*F*u*z/2 + 19*F*z^2 - 91*F/2 + 29*G*u*z^2/2 - 91*G*u/2 - 13*G*z^3/2 + 11*G*z/2 - 126*H*u*z^4 + 290*H*u*z^2 - 108*H*u + 165*H*z^5/2 - 475*H*z^3/2 + 221*H*z/2 + 9*J*u*z^6/2 - 51*J*u*z^4/4 - 27*J*z^7/8 + 123*J*z^5/8 - 18*J*z^3 - 9*R*u*z^5 + 51*R*u*z^3/2 + 27*R*z^6/4 - 123*R*z^4/4 + 36*R*z^2 + 327*U*u*z^5/4 - 138*U*u*z^3 + 65*U*u*z/2 - 471*U*z^6/8 + 1267*U*z^4/8 - 575*U*z^2/8 - 51*U/2 + 4885*V*u*z^5/8 - 15457*V*u*z^3/8 + 1186*V*u*z - 6925*V*z^6/16 + 14693*V*z^4/8 - 8801*V*z^2/4 + 660*V=0 := by
  letI : CharZero (ResidueField O) := co.characteristic
  have core : -52*A*u*z^3 + 70*A*u*z + 81*A*z^4/2 - 123*A*z^2 + 165*A - 11*D*u*z/2 + 19*D*z^2 - 91*D/2 + 29*H*u*z^2/2 - 91*H*u/2 - 13*H*z^3/2 + 11*H*z/2 - 3*J*u*z^4/8 + 3*J*z^5/8 - 9*J*z^3/4 + 3*R*u*z^3/4 - 3*R*z^4/4 + 9*R*z^2/2 - 61*U*u*z^3/8 + 41*U*u*z/8 + 6*U*z^4 - 13*U*z^2/2 - 17*U/4 - 569*V*u*z^3/8 + 214*V*u*z + 51*V*z^4 - 1923*V*z^2/8 + 330*V=0 := by
    apply (mul_eq_zero.mp (show z^2*(-52*A*u*z^3 + 70*A*u*z + 81*A*z^4/2 - 123*A*z^2 + 165*A - 11*D*u*z/2 + 19*D*z^2 - 91*D/2 + 29*H*u*z^2/2 - 91*H*u/2 - 13*H*z^3/2 + 11*H*z/2 - 3*J*u*z^4/8 + 3*J*z^5/8 - 9*J*z^3/4 + 3*R*u*z^3/4 - 3*R*z^4/4 + 9*R*z^2/2 - 61*U*u*z^3/8 + 41*U*u*z/8 + 6*U*z^4 - 13*U*z^2/2 - 17*U/4 - 569*V*u*z^3/8 + 214*V*u*z + 51*V*z^4 - 1923*V*z^2/8 + 330*V)=0 from ?_)).resolve_left (pow_ne_zero 2 nz)
    linear_combination (z^2/2)*r2 + (3*u*z^2 + 3*z^3/2)*r1 + (-7*z^2)*r3 + (-21*A*z^4 + 36*A*z^2 - 3*F*z^2 - 3*H*z^3 - 21*U*z^4/4 + 9*U*z^2 - 165*V*z^4/2 + 72*V*z^2)*hz
  have ob := (((((negPair74 ((((((du.times dz).times dz).times dz).times dz).times dJ).num 3)).add ((negPair74 (((((du.times dz).times dz).times dz).times dA).num 416)).add (((((du.times dz).times dz).times dz).times dR).num 6))).add (((negPair74 (((((du.times dz).times dz).times dz).times dU).num 61)).add (negPair74 (((((du.times dz).times dz).times dz).times dV).num 569))).add (((((du.times dz).times dz).times dH).num 116).add (((du.times dz).times dA).num 560)))).add (((negPair74 (((du.times dz).times dD).num 44)).add ((((du.times dz).times dU).num 41).add (((du.times dz).times dV).num 1712))).add (((negPair74 ((du.times dH).num 364)).add ((((((dz.times dz).times dz).times dz).times dz).times dJ).num 3)).add ((((((dz.times dz).times dz).times dz).times dA).num 324).add (negPair74 (((((dz.times dz).times dz).times dz).times dR).num 6)))))).add ((((((((dz.times dz).times dz).times dz).times dU).num 48).add ((((((dz.times dz).times dz).times dz).times dV).num 408).add (negPair74 ((((dz.times dz).times dz).times dH).num 52)))).add (((negPair74 ((((dz.times dz).times dz).times dJ).num 18)).add (negPair74 (((dz.times dz).times dA).num 984))).add ((((dz.times dz).times dR).num 36).add (((dz.times dz).times dD).num 152)))).add (((negPair74 (((dz.times dz).times dU).num 52)).add ((negPair74 (((dz.times dz).times dV).num 1923)).add ((dz.times dH).num 44))).add (((dA.num 1320).add (negPair74 (dD.num 364))).add ((negPair74 (dU.num 34)).add (dV.num 2640))))))
  simp only [Nat.cast_ofNat,Nat.cast_one] at ob
  have out := ob.zero g (by linear_combination 8*core)
  linear_combination (1/8)*out + (116*A*u^2*z^2 - 364*A*u^2 - 688*A*u*z^3 + 806*A*u*z + 801*A*z^4 - 1225*A*z^2 + 330*A - 55*D*u*z + 435*D*z^2/2 - 273*D + 232*H*u*z^2 - 546*H*u - 168*H*z^3 + 236*H*z - 9*J*u*z^4/2 + 27*J*z^5/4 - 18*J*z^3 + 9*R*u*z^3 - 27*R*z^4/2 + 36*R*z^2 - 183*U*u*z^3/2 + 41*U*u*z + 471*U*z^4/4 - 145*U*z^2/2 - 17*U - 2845*V*u*z^3/4 + 1284*V*u*z + 6925*V*z^4/8 - 8337*V*z^2/4 + 660*V)*hz

end QSR.Integration.Ord.AxisField.Lower.CrossAM
