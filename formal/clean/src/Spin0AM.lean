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


theorem spin0 (co : ConstantsIn O) (g : Tangent69 h O η)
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
    (r0 : -2*A*u*z + 2*A*z^2 - 6*A + D + H*u - U*u*z/4 + U*z^2/4 - U/2 - 8*V*u*z + 29*V*z^2/4 - 12*V=0)
    : 16*A*u*z^3 - 16*A*u*z - 12*A*z^4 + 27*A*z^2 - 12*A + D*u*z - D*z^2 + F + G*u - 4*H*u*z^2 + 2*H*z^3 - H*z + 2*U*u*z^3 - 3*U*u*z - 3*U*z^4/2 + 17*U*z^2/4 - 3*U + 183*V*u*z^3/4 - 44*V*u*z - 135*V*z^4/4 + 143*V*z^2/2 - 24*V=0 := by
  letI : CharZero (ResidueField O) := co.characteristic
  have core := r0
  have ob := ((((negPair74 (((du.times dz).times dA).num 8)).add (negPair74 (((du.times dz).times dU).num 1))).add ((negPair74 (((du.times dz).times dV).num 32)).add (((du.times dH).num 4).add (((dz.times dz).times dA).num 8)))).add (((((dz.times dz).times dU).num 1).add ((((dz.times dz).times dV).num 29).add (negPair74 (dA.num 24)))).add ((dD.num 4).add ((negPair74 (dU.num 2)).add (negPair74 (dV.num 48))))))
  simp only [Nat.cast_ofNat,Nat.cast_one] at ob
  have out := ob.zero g (by linear_combination 4*core)
  linear_combination (1/4)*out + (8*A*u^2 - 20*A*u*z + 24*A*z^2 - 12*A + 6*D + 12*H*u - 4*H*z - 2*U*u*z + 3*U*z^2 - 2*U - 48*V*u*z + 135*V*z^2/2 - 24*V)*hz

end QSR.Integration.Ord.AxisField.Lower.CrossAM
