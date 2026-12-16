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

theorem xqW1k (dx : Pair74 h O η 1 x (6*x^2-7*x*y+8*y^2))
    (dy : Pair74 h O η 1 y (4*x*y-3*y^2)) :
    Pair74 h O η 1 (4*x^2 - 6*x*y + 8*y^2) (48*x^3 - 116*x^2*y + 188*x*y^2 - 96*y^3) ∧
    Pair74 h O η 1 (32*x^3 - 84*x^2*y + 144*x*y^2 - 80*y^3) (576*x^4 - 2016*x^3*y + 4212*x^2*y^2 - 4176*x*y^3 + 1872*y^4) ∧
    Pair74 h O η 1 (-4*x*y + 2*y^2) (-40*x^2*y + 56*x*y^2 - 44*y^3) := by
  refine ⟨?_,?_,?_⟩
  · have z := (((dx.times dx).num 4).add ((negPair74 ((dx.times dy).num 6)).add ((dy.times dy).num 8)))
    simp only [Nat.cast_ofNat] at z
    convert z using 1 <;> ring
  · have z := ((((dx.times (dx.times dx)).num 32).add (negPair74 ((dx.times (dx.times dy)).num 84))).add (((dx.times (dy.times dy)).num 144).add (negPair74 ((dy.times (dy.times dy)).num 80))))
    simp only [Nat.cast_ofNat] at z
    convert z using 1 <;> ring
  · have z := ((negPair74 ((dx.times dy).num 4)).add ((dy.times dy).num 2))
    simp only [Nat.cast_ofNat] at z
    convert z using 1 <;> ring

end QSR.Integration.Ord.AxisField.Lower
