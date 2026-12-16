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

theorem diff12jO (co : ConstantsIn O) (g : Tangent69 h O η)
    (dp : Pair74 h O η 1 p (-2*(p+1)*(p+2))) (dt : Pair74 h O η 1 t ((2-p)*t))
    (dw : Pair74 h O η 1 w 0) (dA : Pair74 h O η 1 A (2*(p-2)*A)) (dJ : Pair74 h O η 1 J 0)
    (dx : Pair74 h O η L X (dx2j p t w A X Y B E)) (dy : Pair74 h O η L Y (dy2j p t w A X Y B E))
    (db : Pair74 h O η L B (-8*X-8*(p+2)*Y-2*(p+1)*B)) (de : Pair74 h O η L E (-p*E))
    (obs : rOne2jO p t w A J X Y B E=0) : rTwo2jO p t w A J X Y B E=0 := by
  letI : CharZero (ResidueField O) := co.characteristic
  have u := ((((((negPair74 ((dA.times (dp.times (dp.times (dp.times (dp.times (dp.times de)))))).num 12864)).add ((dt.times (dp.times (dp.times (dp.times (dp.times de))))).num 84)).add ((negPair74 ((dw.times (dp.times (dp.times (dp.times (dp.times de))))).num 2328)).add (negPair74 ((dA.times (dp.times (dp.times (dp.times (dp.times de))))).num 120192)))).add ((((dp.times (dp.times (dp.times (dp.times dy)))).num 1344).add (negPair74 ((dp.times (dp.times (dp.times (dp.times db)))).num 168))).add (((dt.times (dp.times (dp.times (dp.times de)))).num 978).add (negPair74 ((dw.times (dp.times (dp.times (dp.times de)))).num 7776))))).add ((((negPair74 ((dA.times (dp.times (dp.times (dp.times de)))).num 493440)).add ((dJ.times (dp.times (dp.times (dp.times de)))).num 1920)).add (((dp.times (dp.times (dp.times dx))).num 432).add ((dp.times (dp.times (dp.times dy))).num 10176))).add (((negPair74 ((dp.times (dp.times (dp.times db))).num 1140)).add ((dt.times (dp.times (dp.times de))).num 4560)).add ((negPair74 ((dw.times (dp.times (dp.times de))).num 18912)).add ((negPair74 ((dA.times (dp.times (dp.times de))).num 1003776)).add ((dJ.times (dp.times (dp.times de))).num 7488)))))).add ((((((dp.times (dp.times dx)).num 2208).add ((dp.times (dp.times dy)).num 32448)).add ((negPair74 ((dp.times (dp.times db)).num 3504)).add ((dt.times (dp.times de)).num 8304))).add (((negPair74 ((dw.times (dp.times de)).num 19104)).add (negPair74 ((dA.times (dp.times de)).num 966144))).add (((dJ.times (dp.times de)).num 9216).add ((dp.times dx).num 5088)))).add (((((dp.times dy).num 39744).add (negPair74 ((dp.times db).num 3264))).add (((dt.times de).num 5136).add (negPair74 ((dw.times de).num 4800)))).add (((negPair74 ((dA.times de).num 353280)).add ((dJ.times de).num 3840)).add ((dx.num 3648).add ((dy.num 16512).add (negPair74 (db.num 672))))))))
  simp only [Nat.cast_ofNat,Nat.cast_one] at u
  unfold rOne2jO at obs
  have z := u.zero g (by linear_combination obs)
  unfold dx2j dy2j at z
  unfold rTwo2jO
  linear_combination z

end QSR.Integration.Ord.AxisField.Lower
