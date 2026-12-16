import TickS2k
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
theorem nextS2k
    (rp : Reduces O (R*R*(rowP2k p t w A J X Y B η Dx Dy DDy)) (-32*Y₀^2))
    (rx : Reduces O (R*R*(64*(Dx-dx2k p t w A X Y B η))) (16*B₀*X₀ - 128*X₀*Y₀))
    (r : Reduces O (R*R*(rOne2k p t w A J X Y B η)) (-9*B₀^2*p₀^2 - 24*B₀^2*p₀ - 12*B₀^2 - 78*B₀*X₀*p₀^2 - 72*B₀*X₀*p₀ + 72*B₀*X₀ + 144*B₀*Y₀*p₀^2 + 600*B₀*Y₀*p₀ + 192*B₀*Y₀ + 312*X₀^2*p₀ + 480*X₀^2 + 456*X₀*Y₀*p₀^2 + 1200*X₀*Y₀*p₀ + 96*X₀*Y₀ - 384*Y₀^2*p₀^2 - 2112*Y₀^2*p₀ - 960*Y₀^2)) :
    Reduces O (R*R*(rTwo2k p t w A J X Y B η)) (111*B₀^2*p₀^3 + 372*B₀^2*p₀^2 + 156*B₀^2*p₀ - 72*B₀^2 + 582*B₀*X₀*p₀^3 + 624*B₀*X₀*p₀^2 - 1152*B₀*X₀*p₀ - 1776*B₀*X₀ - 1356*B₀*Y₀*p₀^3 - 6504*B₀*Y₀*p₀^2 - 4320*B₀*Y₀*p₀ + 480*B₀*Y₀ - 2328*X₀^2*p₀^2 - 6336*X₀^2*p₀ - 4224*X₀^2 - 3336*X₀*Y₀*p₀^3 - 8304*X₀*Y₀*p₀^2 - 672*X₀*Y₀*p₀ + 6528*X₀*Y₀ + 3168*Y₀^2*p₀^3 + 20160*Y₀^2*p₀^2 + 18048*Y₀^2*p₀ + 1536*Y₀^2) := by
  letI : CharZero (ResidueField O) := c.co.characteristic
  have num (i : ℕ) : Reduces O (i:K) i := by simpa only [map_natCast] using c.co.specialize (i:ℂ)
  have rw1 := Reduces.self (⟨_,c.iw⟩ : O)
  change Reduces O W1 _ at rw1
  have pe : Pair74 h O η (R*R) (-9*B₀^2*p₀^2 - 24*B₀^2*p₀ - 12*B₀^2 - 78*B₀*X₀*p₀^2 - 72*B₀*X₀*p₀ + 72*B₀*X₀ + 144*B₀*Y₀*p₀^2 + 600*B₀*Y₀*p₀ + 192*B₀*Y₀ + 312*X₀^2*p₀ + 480*X₀^2 + 456*X₀*Y₀*p₀^2 + 1200*X₀*Y₀*p₀ + 96*X₀*Y₀ - 384*Y₀^2*p₀^2 - 2112*Y₀^2*p₀ - 960*Y₀^2) (111*B₀^2*p₀^3 + 372*B₀^2*p₀^2 + 156*B₀^2*p₀ - 72*B₀^2 + 582*B₀*X₀*p₀^3 + 744*B₀*X₀*p₀^2 - 1488*B₀*X₀*p₀ - 1200*B₀*X₀ - 1368*B₀*Y₀*p₀^3 - 6096*B₀*Y₀*p₀^2 - 4560*B₀*Y₀*p₀ - 2328*X₀^2*p₀^2 - 5664*X₀^2*p₀ - 2304*X₀^2 - 3336*X₀*Y₀*p₀^3 - 9696*X₀*Y₀*p₀^2 - 1248*X₀*Y₀*p₀ + 4032*X₀*Y₀ + 3408*Y₀^2*p₀^3 + 18528*Y₀^2*p₀^2 + 17856*Y₀^2*p₀ + 2688*Y₀^2) := by
    have a := ((((((c.fp.times (c.fp.times (c.good.dx.mul c.good.dy))).num 456).add (negPair74 ((c.fp.times (c.fp.times (c.good.dx.mul c.good.db))).num 78))).add ((negPair74 ((c.fp.times (c.fp.times (c.good.dy.mul c.good.dy))).num 384)).add ((c.fp.times (c.fp.times (c.good.dy.mul c.good.db))).num 144))).add (((negPair74 ((c.fp.times (c.fp.times (c.good.db.mul c.good.db))).num 9)).add ((c.fp.times (c.good.dx.mul c.good.dx)).num 312)).add (((c.fp.times (c.good.dx.mul c.good.dy)).num 1200).add (negPair74 ((c.fp.times (c.good.dx.mul c.good.db)).num 72))))).add ((((negPair74 ((c.fp.times (c.good.dy.mul c.good.dy)).num 2112)).add ((c.fp.times (c.good.dy.mul c.good.db)).num 600)).add ((negPair74 ((c.fp.times (c.good.db.mul c.good.db)).num 24)).add ((c.good.dx.mul c.good.dx).num 480))).add ((((c.good.dx.mul c.good.dy).num 96).add ((c.good.dx.mul c.good.db).num 72)).add ((negPair74 ((c.good.dy.mul c.good.dy).num 960)).add (((c.good.dy.mul c.good.db).num 192).add (negPair74 ((c.good.db.mul c.good.db).num 12)))))))
    simp only [Nat.cast_ofNat,Nat.cast_one,dx2k,dy2k] at a
    convert a using 1 <;> ring
  have de := (tickS2k c).lift c.g r pe
  have re : Reduces O (R*R*(-240*A*η*X*p^4 + 9600*A*η*X*p^3 + 2304*A*η*X*p^2 - 26112*A*η*X*p - 8448*A*η*X + 36*B*X*p^2 - 816*B*X*p + 240*B*X - 12*B*Y*p^3 + 408*B*Y*p^2 - 240*B*Y*p - 480*B*Y - 480*η^2*W1*p^4 - 1200*η^2*W1*p^3 - 7680*η^2*W1*p^2 - 5760*η^2*W1*p - 768*η*J*X*p^3 + 2304*η*J*X*p + 768*η*J*X - 1920*η*X*p^3*w - 216*η*X*p^2*t - 3600*η*X*p^2*w + 528*η*X*p*t - 15360*η*X*p*w + 1200*η*X*t - 5760*η*X*w + 672*X^2*p + 1920*X^2 - 720*X*Y*p^2 + 3264*X*Y*p + 192*X*Y)) (36*B₀*X₀*p₀^2 - 816*B₀*X₀*p₀ + 240*B₀*X₀ - 12*B₀*Y₀*p₀^3 + 408*B₀*Y₀*p₀^2 - 240*B₀*Y₀*p₀ - 480*B₀*Y₀ + 672*X₀^2*p₀ + 1920*X₀^2 - 720*X₀*Y₀*p₀^2 + 3264*X₀*Y₀*p₀ + 192*X₀*Y₀) := by
    have a := ((((((((num 240).mul c.rp).mul (c.rp.mul c.rp)).mul ((c.rp.mul c.rA).mul (c.rX.mul c.rE))).neg.add (((((num 480).mul c.rp).mul (c.rp.mul c.rp)).mul ((c.rp.mul c.rE).mul (c.rE.mul rw1))).neg.add (((num 1920).mul (c.rp.mul c.rp)).mul ((c.rp.mul c.rw).mul (c.rX.mul c.rE))).neg)).add (((((num 9600).mul (c.rp.mul c.rp)).mul ((c.rp.mul c.rA).mul (c.rX.mul c.rE))).add (((num 768).mul (c.rp.mul c.rp)).mul ((c.rp.mul c.rJ).mul (c.rX.mul c.rE))).neg).add ((((num 12).mul (c.rp.mul c.rp)).mul (c.rp.mul (c.rY.mul c.rB))).neg.add (((num 1200).mul (c.rp.mul c.rp)).mul ((c.rp.mul c.rE).mul (c.rE.mul rw1))).neg))).add ((((((num 216).mul (c.rp.mul c.rp)).mul (c.rt.mul (c.rX.mul c.rE))).neg.add (((num 3600).mul (c.rp.mul c.rp)).mul (c.rw.mul (c.rX.mul c.rE))).neg).add ((((num 2304).mul (c.rp.mul c.rp)).mul (c.rA.mul (c.rX.mul c.rE))).add (((num 720).mul c.rp).mul (c.rp.mul (c.rX.mul c.rY))).neg)).add (((((num 36).mul c.rp).mul (c.rp.mul (c.rX.mul c.rB))).add (((num 408).mul c.rp).mul (c.rp.mul (c.rY.mul c.rB)))).add ((((num 7680).mul (c.rp.mul c.rp)).mul (c.rE.mul (c.rE.mul rw1))).neg.add (((num 528).mul c.rp).mul (c.rt.mul (c.rX.mul c.rE))))))).add (((((((num 15360).mul c.rp).mul (c.rw.mul (c.rX.mul c.rE))).neg.add (((num 26112).mul c.rp).mul (c.rA.mul (c.rX.mul c.rE))).neg).add ((((num 2304).mul c.rp).mul (c.rJ.mul (c.rX.mul c.rE))).add (((num 672).mul c.rp).mul (c.rX.mul c.rX)))).add (((((num 3264).mul c.rp).mul (c.rX.mul c.rY)).add (((num 816).mul c.rp).mul (c.rX.mul c.rB)).neg).add ((((num 240).mul c.rp).mul (c.rY.mul c.rB)).neg.add (((num 5760).mul c.rp).mul (c.rE.mul (c.rE.mul rw1))).neg))).add ((((((num 1200).mul c.rt).mul (c.rX.mul c.rE)).add (((num 5760).mul c.rw).mul (c.rX.mul c.rE)).neg).add ((((num 8448).mul c.rA).mul (c.rX.mul c.rE)).neg.add (((num 768).mul c.rJ).mul (c.rX.mul c.rE)))).add ((((num 1920).mul (c.rX.mul c.rX)).add ((num 192).mul (c.rX.mul c.rY))).add (((num 240).mul (c.rX.mul c.rB)).add ((num 480).mul (c.rY.mul c.rB)).neg)))))
    simp only [Nat.cast_ofNat,Nat.cast_one] at a
    convert a using 1 <;> ring
  have d := ((de.sub (((((num 21).mul (c.rp.mul c.rp)).add (((num 120).mul c.rp).add (num 84))).div (num 4) (by norm_num)).mul rx)).sub (((((((num 15).mul c.rp).mul (c.rp.mul c.rp)).neg.add ((num 102).mul (c.rp.mul c.rp))).add (((num 12).mul c.rp).add (num 72).neg)).div (num 2) (by norm_num)).mul rp)).sub re
  simp only [Nat.cast_ofNat,Nat.cast_one] at d
  convert d using 1 <;> ring

end QSR.Integration.Ord.AxisField.Lower
