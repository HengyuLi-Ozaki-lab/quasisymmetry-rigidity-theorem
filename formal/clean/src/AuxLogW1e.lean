import BridgeLogW1e
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 85000000
set_option maxRecDepth 45000

variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {η : K}
    {r c e : ResidueField O}

theorem aux_derivativeLogW1e (co : ConstantsIn O) (g : LogW1e h O η)
    (hr1 : Pair74 h O η 1 r (2*r*c*(1+r))) (hc1 : Pair74 h O η 1 c e)
    (root : auxW2c r c=0) : rateW2c r c e=0 := by
  have num (n:ℕ) : Pair74 h O η 1 (n:ResidueField O) 0 := by
    simpa only [map_natCast] using Pair74.cst (h:=h) (η:=η) co (n:ℂ)
  have hr2 := hr1.times hr1
  have hr3 := hr1.times hr2
  have hr4 := hr2.times hr2
  have hc2 := hc1.times hc1
  have hc3 := hc1.times hc2
  have hc4 := hc2.times hc2
  have hc5 := hc2.times hc3
  have hc6 := hc3.times hc3
  have d := ((((((num 1).times (hr3.times hc6)).add ((num 64).times (hr4.times hc5))).add (((num 34).times (hr3.times hc5)).add (((num 384).times (hr4.times hc4)).add (negPair74 ((num 77).times (hr3.times hc4)))))).add (((negPair74 ((num 77).times (hr2.times hc4))).add ((num 608).times (hr4.times hc3))).add ((negPair74 ((num 1390).times (hr3.times hc3))).add ((negPair74 ((num 286).times (hr2.times hc3))).add ((num 96).times (hr4.times hc2)))))).add ((((negPair74 ((num 2716).times (hr3.times hc2))).add ((num 1020).times (hr2.times hc2))).add (((num 136).times (hr1.times hc2)).add (((num 4).times (hr4.times hc1)).add (negPair74 ((num 40).times (hr3.times hc1)))))).add ((((num 4076).times (hr2.times hc1)).add (((num 184).times (hr1.times hc1)).add ((num 16).times hr3))).add ((negPair74 ((num 416).times hr2)).add ((negPair74 ((num 2896).times hr1)).add (negPair74 (num 800)))))))
  simp only [Nat.cast_one,Nat.cast_ofNat] at d
  unfold auxW2c at root
  have w := d.zeroLogW1e g (by linear_combination root)
  unfold rateW2c
  linear_combination w

end QSR.Integration.Ord.AxisField.Lower
