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

theorem diff02jO (co : ConstantsIn O) (g : Tangent69 h O η)
    (dp : Pair74 h O η 1 p (-2*(p+1)*(p+2))) (dt : Pair74 h O η 1 t ((2-p)*t))
    (dw : Pair74 h O η 1 w 0) (dA : Pair74 h O η 1 A (2*(p-2)*A)) (dJ : Pair74 h O η 1 J 0)
    (dx : Pair74 h O η L X (dx2j p t w A X Y B E)) (dy : Pair74 h O η L Y (dy2j p t w A X Y B E))
    (db : Pair74 h O η L B (-8*X-8*(p+2)*Y-2*(p+1)*B)) (de : Pair74 h O η L E (-p*E))
    (obs : obs2j p t w A J X Y B E=0) : rOne2jO p t w A J X Y B E=0 := by
  letI : CharZero (ResidueField O) := co.characteristic
  have u := ((((((dA.times (dp.times (dp.times (dp.times (dp.times de))))).num 1344).add ((negPair74 ((dt.times (dp.times (dp.times (dp.times de)))).num 9)).add ((dw.times (dp.times (dp.times (dp.times de)))).num 240))).add (((dA.times (dp.times (dp.times (dp.times de)))).num 10944).add ((negPair74 ((dp.times (dp.times (dp.times dy))).num 144)).add ((dp.times (dp.times (dp.times db))).num 18)))).add (((negPair74 ((dt.times (dp.times (dp.times de))).num 90)).add ((negPair74 ((dw.times (dp.times (dp.times de))).num 264)).add ((dA.times (dp.times (dp.times de))).num 43776))).add (((negPair74 ((dJ.times (dp.times (dp.times de))).num 384)).add (negPair74 ((dp.times (dp.times dx)).num 48))).add ((negPair74 ((dp.times (dp.times dy)).num 960)).add ((dp.times (dp.times db)).num 108))))).add ((((negPair74 ((dt.times (dp.times de)).num 420)).add (((dw.times (dp.times de)).num 816).add ((dA.times (dp.times de)).num 72960))).add ((negPair74 ((dJ.times (dp.times de)).num 960)).add ((negPair74 ((dp.times dx).num 144)).add (negPair74 ((dp.times dy).num 2976))))).add ((((dp.times db).num 360).add ((negPair74 ((dt.times de).num 480)).add ((dw.times de).num 288))).add ((((dA.times de).num 36864).add (negPair74 ((dJ.times de).num 384))).add ((negPair74 (dx.num 384)).add (negPair74 (dy.num 1536)))))))
  simp only [Nat.cast_ofNat,Nat.cast_one] at u
  unfold obs2j at obs
  have z := u.zero g (by linear_combination obs)
  unfold dx2j dy2j at z
  unfold rOne2jO
  linear_combination z

end QSR.Integration.Ord.AxisField.Lower
