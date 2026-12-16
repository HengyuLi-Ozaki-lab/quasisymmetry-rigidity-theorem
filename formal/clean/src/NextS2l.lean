import TickS2l
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 1800000000
set_option maxRecDepth 170000
attribute [local instance] czW1f

noncomputable def traceS2l {F : Type} [Field F] (p₀ t₀ w₀ A₀ J₀ X₀ Y₀ B₀ W₀ P₁ X₁ dS : F) : F :=
  dS-(21*p₀^2/4 + 30*p₀ + 21)*X₁-(-15*p₀^3/2 + 51*p₀^2 + 6*p₀ - 36)*P₁-(-240*A₀*X₀*p₀^4 + 9600*A₀*X₀*p₀^3 + 2304*A₀*X₀*p₀^2 - 26112*A₀*X₀*p₀ - 8448*A₀*X₀ + 36*B₀*X₀*p₀^2 - 816*B₀*X₀*p₀ + 240*B₀*X₀ - 12*B₀*Y₀*p₀^3 + 408*B₀*Y₀*p₀^2 - 240*B₀*Y₀*p₀ - 480*B₀*Y₀ - 768*J₀*X₀*p₀^3 + 2304*J₀*X₀*p₀ + 768*J₀*X₀ - 480*W₀*p₀^4 - 1200*W₀*p₀^3 - 7680*W₀*p₀^2 - 5760*W₀*p₀ + 672*X₀^2*p₀ + 1920*X₀^2 - 720*X₀*Y₀*p₀^2 + 3264*X₀*Y₀*p₀ + 192*X₀*Y₀ - 1920*X₀*p₀^3*w₀ - 216*X₀*p₀^2*t₀ - 3600*X₀*p₀^2*w₀ + 528*X₀*p₀*t₀ - 15360*X₀*p₀*w₀ + 1200*X₀*t₀ - 5760*X₀*w₀)

variable {Ω : Set V} {B₁ u : Target.Field} {Ψ : Scalar} {m : Mark Ω B₁ Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {η R p t w A J X Y B Dx Dy DDy W1 : K}
variable {p₀ t₀ w₀ A₀ J₀ X₀ Y₀ B₀ : ResidueField O}
variable (c : Dynamics2l h O η R p t w A J X Y B Dx Dy DDy W1 p₀ t₀ w₀ A₀ J₀ X₀ Y₀ B₀)

variable {P₁ H₁ G₁ X₁ O₁ S₁ dP dO dS W₀ : ResidueField O}

include c in
theorem nextS2l
    (rp : Reduces O (R*R*(rowP2k p t w A J X Y B η Dx Dy DDy)) P₁)
    (rx : Reduces O (R*R*(64*(Dx-dx2k p t w A X Y B η))) X₁)
    (r : Reduces O (R*R*(rOne2k p t w A J X Y B η)) S₁)
    (rw1 : Reduces O W1 W₀) (pe : Pair74 h O η (R*R) S₁ dS) :
    Reduces O (R*R*(rTwo2k p t w A J X Y B η)) (traceS2l p₀ t₀ w₀ A₀ J₀ X₀ Y₀ B₀ W₀ P₁ X₁ dS) := by
  letI : CharZero (ResidueField O) := c.co.characteristic
  have num (i : ℕ) : Reduces O (i:K) i := by simpa only [map_natCast] using c.co.specialize (i:ℂ)
  have de := (tickS2l c).lift c.g r pe
  have re : Reduces O (R*R*(-240*A*η*X*p^4 + 9600*A*η*X*p^3 + 2304*A*η*X*p^2 - 26112*A*η*X*p - 8448*A*η*X + 36*B*X*p^2 - 816*B*X*p + 240*B*X - 12*B*Y*p^3 + 408*B*Y*p^2 - 240*B*Y*p - 480*B*Y - 480*η^2*W1*p^4 - 1200*η^2*W1*p^3 - 7680*η^2*W1*p^2 - 5760*η^2*W1*p - 768*η*J*X*p^3 + 2304*η*J*X*p + 768*η*J*X - 1920*η*X*p^3*w - 216*η*X*p^2*t - 3600*η*X*p^2*w + 528*η*X*p*t - 15360*η*X*p*w + 1200*η*X*t - 5760*η*X*w + 672*X^2*p + 1920*X^2 - 720*X*Y*p^2 + 3264*X*Y*p + 192*X*Y)) (-240*A₀*X₀*p₀^4 + 9600*A₀*X₀*p₀^3 + 2304*A₀*X₀*p₀^2 - 26112*A₀*X₀*p₀ - 8448*A₀*X₀ + 36*B₀*X₀*p₀^2 - 816*B₀*X₀*p₀ + 240*B₀*X₀ - 12*B₀*Y₀*p₀^3 + 408*B₀*Y₀*p₀^2 - 240*B₀*Y₀*p₀ - 480*B₀*Y₀ - 768*J₀*X₀*p₀^3 + 2304*J₀*X₀*p₀ + 768*J₀*X₀ - 480*W₀*p₀^4 - 1200*W₀*p₀^3 - 7680*W₀*p₀^2 - 5760*W₀*p₀ + 672*X₀^2*p₀ + 1920*X₀^2 - 720*X₀*Y₀*p₀^2 + 3264*X₀*Y₀*p₀ + 192*X₀*Y₀ - 1920*X₀*p₀^3*w₀ - 216*X₀*p₀^2*t₀ - 3600*X₀*p₀^2*w₀ + 528*X₀*p₀*t₀ - 15360*X₀*p₀*w₀ + 1200*X₀*t₀ - 5760*X₀*w₀) := by
    have a := ((((((((num 240).mul c.rp).mul (c.rp.mul c.rp)).mul ((c.rp.mul c.rA).mul (c.rX.mul c.rE))).neg.add (((((num 480).mul c.rp).mul (c.rp.mul c.rp)).mul ((c.rp.mul c.rE).mul (c.rE.mul rw1))).neg.add (((num 1920).mul (c.rp.mul c.rp)).mul ((c.rp.mul c.rw).mul (c.rX.mul c.rE))).neg)).add (((((num 9600).mul (c.rp.mul c.rp)).mul ((c.rp.mul c.rA).mul (c.rX.mul c.rE))).add (((num 768).mul (c.rp.mul c.rp)).mul ((c.rp.mul c.rJ).mul (c.rX.mul c.rE))).neg).add ((((num 12).mul (c.rp.mul c.rp)).mul (c.rp.mul (c.rY.mul c.rB))).neg.add (((num 1200).mul (c.rp.mul c.rp)).mul ((c.rp.mul c.rE).mul (c.rE.mul rw1))).neg))).add ((((((num 216).mul (c.rp.mul c.rp)).mul (c.rt.mul (c.rX.mul c.rE))).neg.add (((num 3600).mul (c.rp.mul c.rp)).mul (c.rw.mul (c.rX.mul c.rE))).neg).add ((((num 2304).mul (c.rp.mul c.rp)).mul (c.rA.mul (c.rX.mul c.rE))).add (((num 720).mul c.rp).mul (c.rp.mul (c.rX.mul c.rY))).neg)).add (((((num 36).mul c.rp).mul (c.rp.mul (c.rX.mul c.rB))).add (((num 408).mul c.rp).mul (c.rp.mul (c.rY.mul c.rB)))).add ((((num 7680).mul (c.rp.mul c.rp)).mul (c.rE.mul (c.rE.mul rw1))).neg.add (((num 528).mul c.rp).mul (c.rt.mul (c.rX.mul c.rE))))))).add (((((((num 15360).mul c.rp).mul (c.rw.mul (c.rX.mul c.rE))).neg.add (((num 26112).mul c.rp).mul (c.rA.mul (c.rX.mul c.rE))).neg).add ((((num 2304).mul c.rp).mul (c.rJ.mul (c.rX.mul c.rE))).add (((num 672).mul c.rp).mul (c.rX.mul c.rX)))).add (((((num 3264).mul c.rp).mul (c.rX.mul c.rY)).add (((num 816).mul c.rp).mul (c.rX.mul c.rB)).neg).add ((((num 240).mul c.rp).mul (c.rY.mul c.rB)).neg.add (((num 5760).mul c.rp).mul (c.rE.mul (c.rE.mul rw1))).neg))).add ((((((num 1200).mul c.rt).mul (c.rX.mul c.rE)).add (((num 5760).mul c.rw).mul (c.rX.mul c.rE)).neg).add ((((num 8448).mul c.rA).mul (c.rX.mul c.rE)).neg.add (((num 768).mul c.rJ).mul (c.rX.mul c.rE)))).add ((((num 1920).mul (c.rX.mul c.rX)).add ((num 192).mul (c.rX.mul c.rY))).add (((num 240).mul (c.rX.mul c.rB)).add ((num 480).mul (c.rY.mul c.rB)).neg)))))
    simp only [Nat.cast_ofNat,Nat.cast_one] at a
    convert a using 1 <;> ring
  have d := ((de.sub (((((num 21).mul (c.rp.mul c.rp)).add (((num 120).mul c.rp).add (num 84))).div (num 4) (by norm_num)).mul rx)).sub (((((((num 15).mul c.rp).mul (c.rp.mul c.rp)).neg.add ((num 102).mul (c.rp.mul c.rp))).add (((num 12).mul c.rp).add (num 72).neg)).div (num 2) (by norm_num)).mul rp)).sub re
  simp only [Nat.cast_ofNat,Nat.cast_one] at d
  unfold traceS2l
  convert d using 1 <;> ring

end QSR.Integration.Ord.AxisField.Lower
