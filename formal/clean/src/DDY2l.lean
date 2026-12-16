import Integral2k
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 1600000000
set_option maxRecDepth 250000
attribute [local instance] czW1f
variable {Ω : Set V} {B₀ u : Target.Field} {Ψ : Scalar} {m : Mark Ω B₀ Ψ}
    {h : Ready u m} {O : ValuationSubring K} {η L : K}
    {p t w A J X Y B E : ResidueField O}

noncomputable def ddy2l {F : Type} [Field F] (p t w A X Y B E : F) : F :=
  5*A*E*p^4 - 22*A*E*p^3 - 120*A*E*p^2 - 56*A*E*p + 112*A*E - 5*B*p^2/4 - B*p/2 + B - 15*E*p^2*w + 5*E*p*t/2 - 15*E*p*w + 3*E*t + 5*X*p + 4*X + 11*Y*p^2 + 14*Y*p

theorem ddy2l_spec {DDY : ResidueField O} (co : ConstantsIn O)
    (g : Tangent69 h O η)
    (dp : Pair74 h O η 1 p (-p*(p+2))) (dt : Pair74 h O η 1 t ((2-p)*t))
    (dw : Pair74 h O η 1 w 0) (dA : Pair74 h O η 1 A (2*(p-2)*A))
    (u : Correct2k h O η L p t w A J X Y B E)
    (ddy : Pair74 h O η L (dy2k p t w A X Y B E) DDY) :
    DDY=ddy2l p t w A X Y B E := by
  letI : CharZero (ResidueField O) := co.characteristic
  have dx := u.dx
  have dy := u.dy
  have db := u.db
  have de := u.de
  have r := ((((((dA.times (dp.times (dp.times (dp.times de)))).num 32).add (negPair74 ((dA.times (dp.times (dp.times de))).num 256))).add ((negPair74 ((dw.times (dp.times de)).num 80)).add ((negPair74 ((dA.times (dp.times de)).num 384)).add ((dp.times dy).num 96)))).add (((negPair74 ((dp.times db).num 8)).add ((dt.times de).num 16)).add (((dA.times de).num 512).add ((dx.num 32).add (dy.num 64))))).add (ddy.num 32))
  simp only [Nat.cast_ofNat,Nat.cast_one] at r
  have dr := r.zero g (by unfold dy2k; ring)
  unfold dx2k dy2k at dr
  unfold ddy2l
  linear_combination dr/32

end QSR.Integration.Ord.AxisField.Lower
