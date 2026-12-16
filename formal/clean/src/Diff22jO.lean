import Data2jO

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

theorem diff22jO (co : ConstantsIn O) (g : Tangent69 h O η)
    (dp : Pair74 h O η 1 p (-2*(p+1)*(p+2))) (dt : Pair74 h O η 1 t ((2-p)*t))
    (dw : Pair74 h O η 1 w 0) (dA : Pair74 h O η 1 A (2*(p-2)*A)) (dJ : Pair74 h O η 1 J 0)
    (dx : Pair74 h O η L X (dx2j p t w A X Y B E)) (dy : Pair74 h O η L Y (dy2j p t w A X Y B E))
    (db : Pair74 h O η L B (-8*X-8*(p+2)*Y-2*(p+1)*B)) (de : Pair74 h O η L E (-p*E))
    (obs : rTwo2jO p t w A J X Y B E=0) : rThree2jO p t w A J X Y B E=0 := by
  letI : CharZero (ResidueField O) := co.characteristic
  have u := (((((((dA.times (dp.times (dp.times (dp.times (dp.times (dp.times (dp.times de))))))).num 148224).add (negPair74 ((dt.times (dp.times (dp.times (dp.times (dp.times (dp.times de)))))).num 954))).add (((dw.times (dp.times (dp.times (dp.times (dp.times (dp.times de)))))).num 27024).add (((dA.times (dp.times (dp.times (dp.times (dp.times (dp.times de)))))).num 1563648).add (negPair74 ((dp.times (dp.times (dp.times (dp.times (dp.times dy))))).num 15264))))).add ((((dp.times (dp.times (dp.times (dp.times (dp.times db))))).num 1908).add (negPair74 ((dt.times (dp.times (dp.times (dp.times (dp.times de))))).num 12456))).add (((dw.times (dp.times (dp.times (dp.times (dp.times de))))).num 159840).add (((dA.times (dp.times (dp.times (dp.times (dp.times de))))).num 7120128).add (negPair74 ((dJ.times (dp.times (dp.times (dp.times (dp.times de))))).num 13440)))))).add ((((negPair74 ((dp.times (dp.times (dp.times (dp.times dx)))).num 4800)).add (negPair74 ((dp.times (dp.times (dp.times (dp.times dy)))).num 131712))).add (((dp.times (dp.times (dp.times (dp.times db)))).num 14832).add ((negPair74 ((dt.times (dp.times (dp.times (dp.times de)))).num 63852)).add ((dw.times (dp.times (dp.times (dp.times de)))).num 446064)))).add ((((dA.times (dp.times (dp.times (dp.times de)))).num 17277696).add (negPair74 ((dJ.times (dp.times (dp.times (dp.times de)))).num 72000))).add ((negPair74 ((dp.times (dp.times (dp.times dx))).num 32256)).add ((negPair74 ((dp.times (dp.times (dp.times dy))).num 474048)).add ((dp.times (dp.times (dp.times db))).num 49176)))))).add (((((negPair74 ((dt.times (dp.times (dp.times de))).num 151248)).add ((dw.times (dp.times (dp.times de))).num 641760)).add (((dA.times (dp.times (dp.times de))).num 23066112).add ((negPair74 ((dJ.times (dp.times (dp.times de))).num 140544)).add (negPair74 ((dp.times (dp.times dx)).num 88896))))).add (((negPair74 ((dp.times (dp.times dy)).num 817536)).add ((dp.times (dp.times db)).num 72768)).add ((negPair74 ((dt.times (dp.times de)).num 165696)).add (((dw.times (dp.times de)).num 430464).add ((dA.times (dp.times de)).num 15922176))))).add ((((negPair74 ((dJ.times (dp.times de)).num 119040)).add (negPair74 ((dp.times dx).num 108864))).add ((negPair74 ((dp.times dy).num 663936)).add (((dp.times db).num 43968).add (negPair74 ((dt.times de).num 67296))))).add ((((dw.times de).num 100608).add (((dA.times de).num 4429824).add (negPair74 ((dJ.times de).num 36864)))).add ((negPair74 (dx.num 48000)).add ((negPair74 (dy.num 203520)).add (db.num 7104)))))))
  simp only [Nat.cast_ofNat,Nat.cast_one] at u
  unfold rTwo2jO at obs
  have z := u.zero g (by linear_combination obs)
  unfold dx2j dy2j at z
  unfold rThree2jO
  linear_combination z

end QSR.Integration.Ord.AxisField.Lower
