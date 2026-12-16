import TickX2l
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 1800000000
set_option maxRecDepth 170000
attribute [local instance] czW1f

noncomputable def traceX2l {F : Type} [Field F] (p₀ t₀ w₀ A₀ J₀ X₀ Y₀ B₀ W₀ P₁ H₁ dP : F) : F :=
  dP-H₁-(-p₀ - 6)*P₁-(96*A₀*X₀*p₀^2 - 512*A₀*X₀*p₀ - 384*A₀*X₀ - 8*B₀*X₀ + 8*B₀*Y₀*p₀ - 80*W₀*p₀ + 96*X₀*Y₀ - 80*X₀*w₀)

variable {Ω : Set V} {B₁ u : Target.Field} {Ψ : Scalar} {m : Mark Ω B₁ Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {η R p t w A J X Y B Dx Dy DDy W1 : K}
variable {p₀ t₀ w₀ A₀ J₀ X₀ Y₀ B₀ : ResidueField O}
variable (c : Dynamics2l h O η R p t w A J X Y B Dx Dy DDy W1 p₀ t₀ w₀ A₀ J₀ X₀ Y₀ B₀)

variable {P₁ H₁ G₁ X₁ O₁ S₁ dP dO dS W₀ : ResidueField O}

include c in
theorem nextX2l
    (rp : Reduces O (R*R*(rowP2k p t w A J X Y B η Dx Dy DDy)) P₁)
    (rh : Reduces O (R*R*(rowH2k p t w A J X Y B η Dx Dy DDy)) H₁)
    (rw1 : Reduces O W1 W₀) (pe : Pair74 h O η (R*R) P₁ dP) :
    Reduces O (R*R*(64*(Dx-dx2k p t w A X Y B η))) (traceX2l p₀ t₀ w₀ A₀ J₀ X₀ Y₀ B₀ W₀ P₁ H₁ dP) := by
  letI : CharZero (ResidueField O) := c.co.characteristic
  have num (i : ℕ) : Reduces O (i:K) i := by simpa only [map_natCast] using c.co.specialize (i:ℂ)
  have de := (tickX2l c).lift c.g rp pe
  have re : Reduces O (R*R*(96*A*η*X*p^2 - 512*A*η*X*p - 384*A*η*X - 8*B*X + 8*B*Y*p - 80*η^2*W1*p - 80*η*X*w + 96*X*Y)) (96*A₀*X₀*p₀^2 - 512*A₀*X₀*p₀ - 384*A₀*X₀ - 8*B₀*X₀ + 8*B₀*Y₀*p₀ - 80*W₀*p₀ + 96*X₀*Y₀ - 80*X₀*w₀) := by
    have a := ((((((num 96).mul (c.rp.mul c.rp)).mul (c.rA.mul (c.rX.mul c.rE))).add (((num 512).mul c.rp).mul (c.rA.mul (c.rX.mul c.rE))).neg).add ((((num 8).mul c.rp).mul (c.rY.mul c.rB)).add (((num 80).mul c.rp).mul (c.rE.mul (c.rE.mul rw1))).neg)).add (((((num 80).mul c.rw).mul (c.rX.mul c.rE)).neg.add (((num 384).mul c.rA).mul (c.rX.mul c.rE)).neg).add (((num 96).mul (c.rX.mul c.rY)).add ((num 8).mul (c.rX.mul c.rB)).neg)))
    simp only [Nat.cast_ofNat,Nat.cast_one] at a
    convert a using 1 <;> ring
  have d := ((de.sub rh).sub ((((num 1).mul c.rp).neg.add (num 6).neg).mul rp)).sub re
  simp only [Nat.cast_ofNat,Nat.cast_one] at d
  unfold traceX2l
  convert d using 1 <;> ring

end QSR.Integration.Ord.AxisField.Lower
