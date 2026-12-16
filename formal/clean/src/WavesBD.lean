import DefsBD
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.ExtraBD
open QSR.Target QSR.LocalJet Third IsLocalRing Fast First2x First2z Force2aa CubicI ShiftedAH MixedAK
open PackT PackT.U2 PackT.U2.GenI
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 650000000
set_option maxRecDepth 170000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {η : K} {co : ConstantsIn O}
variable {v t p c q e Q w n b M : ResidueField O} {s : ℂ}
open TestAL JointAR RawAP StationAV



variable {z R X Y x y : K} {ξ u₀ v₀ a2 b2 : ResidueField O}

theorem tangent (ne : η≠0) (re : Reduces O η 0) : Wave O η η 0 0 1 := by
  refine ⟨Reduces.zero O,re,?_⟩
  rw [sub_zero,div_self ne]
  exact Reduces.one O

theorem restB (ne : η≠0) (re : Reduces O η 0)
    (rz : Reduces O z n) (rr : Reduces O R ξ)
    (tX : Wave O η X x u₀ a2) (tY : Wave O η Y y v₀ b2) :
    Reduces O ((BR η z R X Y-BR 0 z R x y)/η) (rB n ξ u₀ v₀ a2 b2) := by
  have te := tangent ne re
  have tn := Wave.zero η rz
  have tξ := Wave.zero η rr
  have r := (((((((Wave.nat O η 8).mul (tX.pow 4)).mul (te.pow 2)).add ((((((Wave.nat O η 4).neg).mul (tX.pow 3)).mul (te.pow 2)).mul (tn.pow 2)).mul tξ)).add ((((((Wave.nat O η 4).neg).mul (tX.pow 3)).mul te).mul tn).add ((((Wave.nat O η 80).neg).mul (tX.pow 3)).mul te))).add ((((((Wave.nat O η 16).mul (tX.pow 2)).mul tY).mul te).add ((((((Wave.nat O η 4).neg).mul (tX.pow 2)).mul te).mul (tn.pow 3)).mul tξ)).add ((((((Wave.nat O η 8).mul (tX.pow 2)).mul te).mul (tn.pow 2)).mul tξ).add ((((Wave.nat O η 4).mul (tX.pow 2)).mul (tn.pow 2)).add (((Wave.nat O η 40).mul (tX.pow 2)).mul tn))))).add (((((Wave.nat O η 112).mul (tX.pow 2)).add (((((((Wave.nat O η 4).neg).mul tX).mul tY).mul te).mul (tn.pow 2)).mul tξ)).add ((((((Wave.nat O η 4).neg).mul tX).mul tY).mul tn).add ((((Wave.nat O η 72).neg).mul tX).mul tY))).add ((((((Wave.nat O η 16).mul tX).mul (tn.pow 3)).mul tξ).add ((((Wave.nat O η 80).mul tX).mul (tn.pow 2)).mul tξ)).add (((Wave.nat O η 8).mul (tY.pow 2)).add ((((((Wave.nat O η 4).neg).mul tY).mul (tn.pow 3)).mul tξ).add ((((Wave.nat O η 8).mul tY).mul (tn.pow 2)).mul tξ)))))).slope
  unfold BR rB
  convert r using 1 <;> push_cast <;> ring

theorem restQ (ne : η≠0) (re : Reduces O η 0)
    (rz : Reduces O z n) (rr : Reduces O R ξ)
    (tX : Wave O η X x u₀ a2) (tY : Wave O η Y y v₀ b2) :
    Reduces O ((QR η z R X Y-QR 0 z R x y)/η) (rQ n ξ u₀ v₀ a2 b2) := by
  have te := tangent ne re
  have tn := Wave.zero η rz
  have tξ := Wave.zero η rr
  have r := (((((Wave.nat O η 8).mul (tX.pow 3)).mul te).add (((((((Wave.nat O η 4).neg).mul (tX.pow 2)).mul te).mul (tn.pow 2)).mul tξ).add (((Wave.nat O η 4).mul (tX.pow 2)).mul tn))).add (((((Wave.nat O η 32).neg).mul (tX.pow 2)).add (((Wave.nat O η 16).mul tX).mul tY)).add (((((Wave.nat O η 16).mul tX).mul (tn.pow 2)).mul tξ).add (((((Wave.nat O η 4).neg).mul tY).mul (tn.pow 2)).mul tξ)))).slope
  unfold QR rQ
  convert r using 1 <;> push_cast <;> ring

end QSR.Integration.Ord.AxisField.Lower.ExtraBD
