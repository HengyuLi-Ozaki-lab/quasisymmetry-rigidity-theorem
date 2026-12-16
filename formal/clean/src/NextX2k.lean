import TickX2k
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 1800000000
set_option maxRecDepth 170000
attribute [local instance] czW1f

variable {Ω : Set V} {B₁ u : Target.Field} {Ψ : Scalar} {m : Mark Ω B₁ Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {η R p t w A J X Y B Dx Dy DDy W1 : K}
variable {p₀ t₀ w₀ A₀ J₀ X₀ Y₀ B₀ : ResidueField O}
variable (c : Dynamics2k h O η R p t w A J X Y B Dx Dy DDy W1 p₀ t₀ w₀ A₀ J₀ X₀ Y₀ B₀)

include c in
theorem nextX2k
    (rp : Reduces O (R*R*(rowP2k p t w A J X Y B η Dx Dy DDy)) (-32*Y₀^2))
    (rh : Reduces O (R*R*(rowH2k p t w A J X Y B η Dx Dy DDy)) (-8*B₀*X₀ - 24*B₀*Y₀*p₀ + 96*X₀*Y₀ + 160*Y₀^2*p₀ - 64*Y₀^2)) :
    Reduces O (R*R*(64*(Dx-dx2k p t w A X Y B η))) (16*B₀*X₀ - 128*X₀*Y₀) := by
  letI : CharZero (ResidueField O) := c.co.characteristic
  have num (i : ℕ) : Reduces O (i:K) i := by simpa only [map_natCast] using c.co.specialize (i:ℂ)
  have rw1 := Reduces.self (⟨_,c.iw⟩ : O)
  change Reduces O W1 _ at rw1
  have pe : Pair74 h O η (R*R) (-32*Y₀^2) (-16*B₀*Y₀*p₀ + 64*X₀*Y₀ + 192*Y₀^2*p₀ + 128*Y₀^2) := by
    have a := (negPair74 ((c.good.dy.mul c.good.dy).num 32))
    simp only [Nat.cast_ofNat,Nat.cast_one,dx2k,dy2k] at a
    convert a using 1 <;> ring
  have de := (tickX2k c).lift c.g rp pe
  have re : Reduces O (R*R*(96*A*η*X*p^2 - 512*A*η*X*p - 384*A*η*X - 8*B*X + 8*B*Y*p - 80*η^2*W1*p - 80*η*X*w + 96*X*Y)) (-8*B₀*X₀ + 8*B₀*Y₀*p₀ + 96*X₀*Y₀) := by
    have a := ((((((num 96).mul (c.rp.mul c.rp)).mul (c.rA.mul (c.rX.mul c.rE))).add (((num 512).mul c.rp).mul (c.rA.mul (c.rX.mul c.rE))).neg).add ((((num 8).mul c.rp).mul (c.rY.mul c.rB)).add (((num 80).mul c.rp).mul (c.rE.mul (c.rE.mul rw1))).neg)).add (((((num 80).mul c.rw).mul (c.rX.mul c.rE)).neg.add (((num 384).mul c.rA).mul (c.rX.mul c.rE)).neg).add (((num 96).mul (c.rX.mul c.rY)).add ((num 8).mul (c.rX.mul c.rB)).neg)))
    simp only [Nat.cast_ofNat,Nat.cast_one] at a
    convert a using 1 <;> ring
  have d := ((de.sub rh).sub ((((num 1).mul c.rp).neg.add (num 6).neg).mul rp)).sub re
  simp only [Nat.cast_ofNat,Nat.cast_one] at d
  convert d using 1 <;> ring

end QSR.Integration.Ord.AxisField.Lower
