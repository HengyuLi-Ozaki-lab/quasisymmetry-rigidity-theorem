import TickR2l
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 1800000000
set_option maxRecDepth 170000
attribute [local instance] czW1f

noncomputable def traceR2l {F : Type} [Field F] (p₀ t₀ w₀ A₀ J₀ X₀ Y₀ B₀ W₀ P₁ X₁ dO : F) : F :=
  dO-(-3*p₀/2 - 15/2)*X₁-(3*p₀^2/2 - 21*p₀ + 6)*P₁-(-2304*A₀*X₀*p₀^2 + 1152*A₀*X₀*p₀ + 4608*A₀*X₀ + 144*B₀*X₀ - 144*B₀*Y₀*p₀ + 144*B₀*Y₀ + 144*J₀*X₀*p₀^2 - 192*J₀*X₀*p₀ - 384*J₀*X₀ + 120*W₀*p₀^3 + 120*W₀*p₀^2 + 1920*W₀*p₀ - 96*X₀^2 + 96*X₀*Y₀*p₀ - 672*X₀*Y₀ + 360*X₀*p₀^2*w₀ + 36*X₀*p₀*t₀ + 240*X₀*p₀*w₀ - 108*X₀*t₀ + 1920*X₀*w₀)

variable {Ω : Set V} {B₁ u : Target.Field} {Ψ : Scalar} {m : Mark Ω B₁ Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {η R p t w A J X Y B Dx Dy DDy W1 : K}
variable {p₀ t₀ w₀ A₀ J₀ X₀ Y₀ B₀ : ResidueField O}
variable (c : Dynamics2l h O η R p t w A J X Y B Dx Dy DDy W1 p₀ t₀ w₀ A₀ J₀ X₀ Y₀ B₀)

variable {P₁ H₁ G₁ X₁ O₁ S₁ dP dO dS W₀ : ResidueField O}

include c in
theorem nextR2l
    (rp : Reduces O (R*R*(rowP2k p t w A J X Y B η Dx Dy DDy)) P₁)
    (rx : Reduces O (R*R*(64*(Dx-dx2k p t w A X Y B η))) X₁)
    (r : Reduces O (R*R*(obs2k p t w A J X Y B η)) O₁)
    (rw1 : Reduces O W1 W₀) (pe : Pair74 h O η (R*R) O₁ dO) :
    Reduces O (R*R*(rOne2k p t w A J X Y B η)) (traceR2l p₀ t₀ w₀ A₀ J₀ X₀ Y₀ B₀ W₀ P₁ X₁ dO) := by
  letI : CharZero (ResidueField O) := c.co.characteristic
  have num (i : ℕ) : Reduces O (i:K) i := by simpa only [map_natCast] using c.co.specialize (i:ℂ)
  have de := (tickR2l c).lift c.g r pe
  have re : Reduces O (R*R*(-2304*A*η*X*p^2 + 1152*A*η*X*p + 4608*A*η*X + 144*B*X - 144*B*Y*p + 144*B*Y + 120*η^2*W1*p^3 + 120*η^2*W1*p^2 + 1920*η^2*W1*p + 144*η*J*X*p^2 - 192*η*J*X*p - 384*η*J*X + 360*η*X*p^2*w + 36*η*X*p*t + 240*η*X*p*w - 108*η*X*t + 1920*η*X*w - 96*X^2 + 96*X*Y*p - 672*X*Y)) (-2304*A₀*X₀*p₀^2 + 1152*A₀*X₀*p₀ + 4608*A₀*X₀ + 144*B₀*X₀ - 144*B₀*Y₀*p₀ + 144*B₀*Y₀ + 144*J₀*X₀*p₀^2 - 192*J₀*X₀*p₀ - 384*J₀*X₀ + 120*W₀*p₀^3 + 120*W₀*p₀^2 + 1920*W₀*p₀ - 96*X₀^2 + 96*X₀*Y₀*p₀ - 672*X₀*Y₀ + 360*X₀*p₀^2*w₀ + 36*X₀*p₀*t₀ + 240*X₀*p₀*w₀ - 108*X₀*t₀ + 1920*X₀*w₀) := by
    have a := (((((((num 120).mul (c.rp.mul c.rp)).mul ((c.rp.mul c.rE).mul (c.rE.mul rw1))).add (((num 360).mul (c.rp.mul c.rp)).mul (c.rw.mul (c.rX.mul c.rE)))).add ((((num 2304).mul (c.rp.mul c.rp)).mul (c.rA.mul (c.rX.mul c.rE))).neg.add ((((num 144).mul (c.rp.mul c.rp)).mul (c.rJ.mul (c.rX.mul c.rE))).add (((num 120).mul (c.rp.mul c.rp)).mul (c.rE.mul (c.rE.mul rw1)))))).add (((((num 36).mul c.rp).mul (c.rt.mul (c.rX.mul c.rE))).add (((num 240).mul c.rp).mul (c.rw.mul (c.rX.mul c.rE)))).add ((((num 1152).mul c.rp).mul (c.rA.mul (c.rX.mul c.rE))).add ((((num 192).mul c.rp).mul (c.rJ.mul (c.rX.mul c.rE))).neg.add (((num 96).mul c.rp).mul (c.rX.mul c.rY)))))).add ((((((num 144).mul c.rp).mul (c.rY.mul c.rB)).neg.add (((num 1920).mul c.rp).mul (c.rE.mul (c.rE.mul rw1)))).add ((((num 108).mul c.rt).mul (c.rX.mul c.rE)).neg.add ((((num 1920).mul c.rw).mul (c.rX.mul c.rE)).add (((num 4608).mul c.rA).mul (c.rX.mul c.rE))))).add (((((num 384).mul c.rJ).mul (c.rX.mul c.rE)).neg.add ((num 96).mul (c.rX.mul c.rX)).neg).add (((num 672).mul (c.rX.mul c.rY)).neg.add (((num 144).mul (c.rX.mul c.rB)).add ((num 144).mul (c.rY.mul c.rB)))))))
    simp only [Nat.cast_ofNat,Nat.cast_one] at a
    convert a using 1 <;> ring
  have d := ((de.sub (((((num 3).mul c.rp).neg.add (num 15).neg).div (num 2) (by norm_num)).mul rx)).sub (((((num 3).mul (c.rp.mul c.rp)).add (((num 42).mul c.rp).neg.add (num 12))).div (num 2) (by norm_num)).mul rp)).sub re
  simp only [Nat.cast_ofNat,Nat.cast_one] at d
  unfold traceR2l
  convert d using 1 <;> ring

end QSR.Integration.Ord.AxisField.Lower
