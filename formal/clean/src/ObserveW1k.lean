import DataW1k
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
    {x y A B C : ResidueField O}

theorem obsNext0W1k (co : ConstantsIn O) (lg : LogW1e h O η)
    (dx : Pair74 h O η 1 x (6*x^2-7*x*y+8*y^2))
    (dy : Pair74 h O η 1 y (4*x*y-3*y^2))
    (dA : Pair74 h O η L A ((2*x-y)*A))
    (dB : Pair74 h O η L B ((2*x-y)*B-2*A))
    (dC : Pair74 h O η L C (-4*x*C))
    (o : obs0W1k x y A B C=0) : obs1W1k x y A B C=0 := by
  letI : CharZero (ResidueField O) := co.characteristic
  have d := (((negPair74 ((dx.times (dx.times (dx.times (dx.times dC)))).num 480)).add (((dx.times (dx.times (dx.times (dy.times dC)))).num 1680).add (negPair74 ((dx.times (dx.times (dy.times (dy.times dC)))).num 3548)))).add ((((dx.times (dy.times (dy.times (dy.times dC)))).num 3529).add (negPair74 ((dy.times (dy.times (dy.times (dy.times dC)))).num 1688))).add ((negPair74 ((dy.times dB).num 13)).add (dA.num 10))))
  simp only [Nat.cast_ofNat] at d
  unfold obs0W1k at o
  have z := d.zeroLogW1e lg (by linear_combination o)
  unfold obs1W1k
  linear_combination z

theorem obsNext1W1k (co : ConstantsIn O) (lg : LogW1e h O η)
    (dx : Pair74 h O η 1 x (6*x^2-7*x*y+8*y^2))
    (dy : Pair74 h O η 1 y (4*x*y-3*y^2))
    (dA : Pair74 h O η L A ((2*x-y)*A))
    (dB : Pair74 h O η L B ((2*x-y)*B-2*A))
    (dC : Pair74 h O η L C (-4*x*C))
    (o : obs1W1k x y A B C=0) : obs2W1k x y A B C=0 := by
  letI : CharZero (ResidueField O) := co.characteristic
  have d := ((((negPair74 ((dx.times (dx.times (dx.times (dx.times (dx.times dC))))).num 9600)).add ((dx.times (dx.times (dx.times (dx.times (dy.times dC))))).num 43680)).add ((negPair74 ((dx.times (dx.times (dx.times (dy.times (dy.times dC))))).num 112448)).add (((dx.times (dx.times (dy.times (dy.times (dy.times dC))))).num 160686).add (negPair74 ((dx.times (dy.times (dy.times (dy.times (dy.times dC))))).num 133488))))).add (((negPair74 ((dx.times (dy.times dB)).num 78)).add ((dx.times dA).num 20)).add (((dy.times (dy.times (dy.times (dy.times (dy.times dC))))).num 48488).add (((dy.times (dy.times dB)).num 52).add ((dy.times dA).num 16)))))
  simp only [Nat.cast_ofNat] at d
  unfold obs1W1k at o
  have z := d.zeroLogW1e lg (by linear_combination o)
  unfold obs2W1k
  linear_combination z

theorem obsNext2W1k (co : ConstantsIn O) (lg : LogW1e h O η)
    (dx : Pair74 h O η 1 x (6*x^2-7*x*y+8*y^2))
    (dy : Pair74 h O η 1 y (4*x*y-3*y^2))
    (dA : Pair74 h O η L A ((2*x-y)*A))
    (dB : Pair74 h O η L B ((2*x-y)*B-2*A))
    (dC : Pair74 h O η L C (-4*x*C))
    (o : obs2W1k x y A B C=0) : obs3W1k x y A B C=0 := by
  letI : CharZero (ResidueField O) := co.characteristic
  have d := ((((negPair74 ((dx.times (dx.times (dx.times (dx.times (dx.times (dx.times dC)))))).num 249600)).add (((dx.times (dx.times (dx.times (dx.times (dx.times (dy.times dC)))))).num 1384320).add (negPair74 ((dx.times (dx.times (dx.times (dx.times (dy.times (dy.times dC)))))).num 4211936)))).add (((dx.times (dx.times (dx.times (dy.times (dy.times (dy.times dC)))))).num 7647576).add ((negPair74 ((dx.times (dx.times (dy.times (dy.times (dy.times (dy.times dC)))))).num 8797314)).add (negPair74 ((dx.times (dx.times (dy.times dB))).num 936))))).add ((((dx.times (dx.times dA)).num 160).add (((dx.times (dy.times (dy.times (dy.times (dy.times (dy.times dC)))))).num 5883056).add ((dx.times (dy.times (dy.times dB))).num 1378))).add ((((dx.times (dy.times dA)).num 92).add (negPair74 ((dy.times (dy.times (dy.times (dy.times (dy.times (dy.times dC)))))).num 1795224))).add ((negPair74 ((dy.times (dy.times (dy.times dB))).num 988)).add (negPair74 ((dy.times (dy.times dA)).num 8))))))
  simp only [Nat.cast_ofNat] at d
  unfold obs2W1k at o
  have z := d.zeroLogW1e lg (by linear_combination o)
  unfold obs3W1k
  linear_combination z

end QSR.Integration.Ord.AxisField.Lower
