import Assembly100

/-! Differentiate the polynomial j using representatives of the
three measured leading motions, with the common rate d retained. -/
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 4400000
set_option maxRecDepth 12000

variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}

theorem jrate103 (h : Ready u m) {O : ValuationSubring K} {η : K} (co : ConstantsIn O)
    {d b t g v : ResidueField O}
    (dt : Pair74 h O η 1 t (d*(-(1+t)*b+t*g)))
    (db : Pair74 h O η 1 b (d*(-(1+t+2*(v-1))*b)))
    (dg : Pair74 h O η 1 g (d*(-((v-1)+t)*g))) :
    let p := v-1
    let t' := -(1+t)*b+t*g
    let b' := -(1+t+2*p)*b
    let g' := -(p+t)*g
    Pair74 h O η 1 (-2*b*t-b+2*g*t-g+t^2-t-1)
      (d*((-2*t-1)*b'+(-2*b+2*g+2*t-1)*t'+(2*t-1)*g')) := by
  have one : Pair74 h O η 1 1 0 := by
    simpa only [map_one] using (Pair74.cst (h:=h) (η:=η) co 1)
  have two : Pair74 h O η 1 2 0 := by
    simpa only [map_ofNat] using (Pair74.cst (h:=h) (η:=η) co 2)
  have left := negPair74 ((two.times (db.times dt)).add db)
  have mid := (two.times (dg.times dt)).add (negPair74 dg)
  have right := ((dt.times dt).add (negPair74 dt)).add (negPair74 one)
  dsimp only
  convert (left.add mid).add right using 1 <;> ring

end QSR.Integration.Ord.AxisField.Lower
