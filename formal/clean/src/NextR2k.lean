import TickR2k
import NextX2k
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
theorem nextR2k
    (rp : Reduces O (R*R*(rowP2k p t w A J X Y B η Dx Dy DDy)) (-32*Y₀^2))
    (rx : Reduces O (R*R*(64*(Dx-dx2k p t w A X Y B η))) (16*B₀*X₀ - 128*X₀*Y₀))
    (r : Reduces O (R*R*(obs2k p t w A J X Y B η)) (12*B₀*X₀*p₀ + 12*B₀*X₀ - 12*B₀*Y₀*p₀ - 24*B₀*Y₀ - 48*X₀^2 - 72*X₀*Y₀*p₀ - 240*X₀*Y₀ + 48*Y₀^2*p₀ + 96*Y₀^2)) :
    Reduces O (R*R*(rOne2k p t w A J X Y B η)) (-9*B₀^2*p₀^2 - 24*B₀^2*p₀ - 12*B₀^2 - 78*B₀*X₀*p₀^2 - 72*B₀*X₀*p₀ + 72*B₀*X₀ + 144*B₀*Y₀*p₀^2 + 600*B₀*Y₀*p₀ + 192*B₀*Y₀ + 312*X₀^2*p₀ + 480*X₀^2 + 456*X₀*Y₀*p₀^2 + 1200*X₀*Y₀*p₀ + 96*X₀*Y₀ - 384*Y₀^2*p₀^2 - 2112*Y₀^2*p₀ - 960*Y₀^2) := by
  letI : CharZero (ResidueField O) := c.co.characteristic
  have num (i : ℕ) : Reduces O (i:K) i := by simpa only [map_natCast] using c.co.specialize (i:ℂ)
  have rw1 := Reduces.self (⟨_,c.iw⟩ : O)
  change Reduces O W1 _ at rw1
  have pe : Pair74 h O η (R*R) (12*B₀*X₀*p₀ + 12*B₀*X₀ - 12*B₀*Y₀*p₀ - 24*B₀*Y₀ - 48*X₀^2 - 72*X₀*Y₀*p₀ - 240*X₀*Y₀ + 48*Y₀^2*p₀ + 96*Y₀^2) (-9*B₀^2*p₀^2 - 24*B₀^2*p₀ - 12*B₀^2 - 78*B₀*X₀*p₀^2 - 96*B₀*X₀*p₀ + 96*B₀*X₀ + 144*B₀*Y₀*p₀^2 + 456*B₀*Y₀*p₀ + 336*B₀*Y₀ + 312*X₀^2*p₀ + 384*X₀^2 + 456*X₀*Y₀*p₀^2 + 1488*X₀*Y₀*p₀ + 384*X₀*Y₀ - 432*Y₀^2*p₀^2 - 1440*Y₀^2*p₀ - 1152*Y₀^2) := by
    have a := ((((negPair74 ((c.fp.times (c.good.dx.mul c.good.dy)).num 72)).add ((c.fp.times (c.good.dx.mul c.good.db)).num 12)).add (((c.fp.times (c.good.dy.mul c.good.dy)).num 48).add (negPair74 ((c.fp.times (c.good.dy.mul c.good.db)).num 12)))).add (((negPair74 ((c.good.dx.mul c.good.dx).num 48)).add (negPair74 ((c.good.dx.mul c.good.dy).num 240))).add (((c.good.dx.mul c.good.db).num 12).add (((c.good.dy.mul c.good.dy).num 96).add (negPair74 ((c.good.dy.mul c.good.db).num 24))))))
    simp only [Nat.cast_ofNat,Nat.cast_one,dx2k,dy2k] at a
    convert a using 1 <;> ring
  have de := (tickR2k c).lift c.g r pe
  have re : Reduces O (R*R*(-2304*A*η*X*p^2 + 1152*A*η*X*p + 4608*A*η*X + 144*B*X - 144*B*Y*p + 144*B*Y + 120*η^2*W1*p^3 + 120*η^2*W1*p^2 + 1920*η^2*W1*p + 144*η*J*X*p^2 - 192*η*J*X*p - 384*η*J*X + 360*η*X*p^2*w + 36*η*X*p*t + 240*η*X*p*w - 108*η*X*t + 1920*η*X*w - 96*X^2 + 96*X*Y*p - 672*X*Y)) (144*B₀*X₀ - 144*B₀*Y₀*p₀ + 144*B₀*Y₀ - 96*X₀^2 + 96*X₀*Y₀*p₀ - 672*X₀*Y₀) := by
    have a := (((((((num 120).mul (c.rp.mul c.rp)).mul ((c.rp.mul c.rE).mul (c.rE.mul rw1))).add (((num 360).mul (c.rp.mul c.rp)).mul (c.rw.mul (c.rX.mul c.rE)))).add ((((num 2304).mul (c.rp.mul c.rp)).mul (c.rA.mul (c.rX.mul c.rE))).neg.add ((((num 144).mul (c.rp.mul c.rp)).mul (c.rJ.mul (c.rX.mul c.rE))).add (((num 120).mul (c.rp.mul c.rp)).mul (c.rE.mul (c.rE.mul rw1)))))).add (((((num 36).mul c.rp).mul (c.rt.mul (c.rX.mul c.rE))).add (((num 240).mul c.rp).mul (c.rw.mul (c.rX.mul c.rE)))).add ((((num 1152).mul c.rp).mul (c.rA.mul (c.rX.mul c.rE))).add ((((num 192).mul c.rp).mul (c.rJ.mul (c.rX.mul c.rE))).neg.add (((num 96).mul c.rp).mul (c.rX.mul c.rY)))))).add ((((((num 144).mul c.rp).mul (c.rY.mul c.rB)).neg.add (((num 1920).mul c.rp).mul (c.rE.mul (c.rE.mul rw1)))).add ((((num 108).mul c.rt).mul (c.rX.mul c.rE)).neg.add ((((num 1920).mul c.rw).mul (c.rX.mul c.rE)).add (((num 4608).mul c.rA).mul (c.rX.mul c.rE))))).add (((((num 384).mul c.rJ).mul (c.rX.mul c.rE)).neg.add ((num 96).mul (c.rX.mul c.rX)).neg).add (((num 672).mul (c.rX.mul c.rY)).neg.add (((num 144).mul (c.rX.mul c.rB)).add ((num 144).mul (c.rY.mul c.rB)))))))
    simp only [Nat.cast_ofNat,Nat.cast_one] at a
    convert a using 1 <;> ring
  have d := ((de.sub (((((num 3).mul c.rp).neg.add (num 15).neg).div (num 2) (by norm_num)).mul rx)).sub (((((num 3).mul (c.rp.mul c.rp)).add (((num 42).mul c.rp).neg.add (num 12))).div (num 2) (by norm_num)).mul rp)).sub re
  simp only [Nat.cast_ofNat,Nat.cast_one] at d
  convert d using 1 <;> ring

end QSR.Integration.Ord.AxisField.Lower
