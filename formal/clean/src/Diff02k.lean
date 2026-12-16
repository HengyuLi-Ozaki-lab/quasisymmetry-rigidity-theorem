import Data2k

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

theorem diff02k (co : ConstantsIn O) (g : Tangent69 h O η)
    (dp : Pair74 h O η 1 p (-p*(p+2))) (dt : Pair74 h O η 1 t ((2-p)*t))
    (dw : Pair74 h O η 1 w 0) (dA : Pair74 h O η 1 A (2*(p-2)*A)) (dJ : Pair74 h O η 1 J 0)
    (dx : Pair74 h O η L X (dx2k p t w A X Y B E)) (dy : Pair74 h O η L Y (dy2k p t w A X Y B E))
    (db : Pair74 h O η L B (-4*X-4*(p+2)*Y-p*B)) (de : Pair74 h O η L E (-p*E))
    (obs : obs2k p t w A J X Y B E=0) : rOne2k p t w A J X Y B E=0 := by
  letI : CharZero (ResidueField O) := co.characteristic
  have u := ((((((dw.times (dp.times (dp.times (dp.times de)))).num 120).add (negPair74 ((dA.times (dp.times (dp.times (dp.times de)))).num 768))).add (((dJ.times (dp.times (dp.times (dp.times de)))).num 48).add (((dt.times (dp.times (dp.times de))).num 18).add ((dw.times (dp.times (dp.times de))).num 120)))).add ((((dA.times (dp.times (dp.times de))).num 576).add (negPair74 ((dJ.times (dp.times (dp.times de))).num 96))).add (((dp.times (dp.times dy)).num 48).add ((negPair74 ((dt.times (dp.times de)).num 108)).add ((dw.times (dp.times de)).num 1920))))).add (((((dA.times (dp.times de)).num 4608).add (negPair74 ((dJ.times (dp.times de)).num 384))).add ((negPair74 ((dp.times dx).num 96)).add ((negPair74 ((dp.times dy).num 672)).add ((dp.times db).num 144)))).add (((negPair74 ((dt.times de).num 288)).add ((dA.times de).num 768)).add ((negPair74 (dx.num 480)).add ((dy.num 192).add (negPair74 (db.num 144)))))))
  simp only [Nat.cast_ofNat,Nat.cast_one] at u
  unfold obs2k at obs
  have z := u.zero g (by linear_combination obs)
  unfold dx2k dy2k at z
  unfold rOne2k
  linear_combination z

end QSR.Integration.Ord.AxisField.Lower
