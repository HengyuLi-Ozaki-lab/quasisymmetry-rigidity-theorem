import Context2l
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 1800000000
set_option maxRecDepth 170000
attribute [local instance] czW1f

noncomputable def traceO2l {F : Type} [Field F] (p₀ P₁ H₁ G₁ X₁ : F) : F :=
  G₁+(3*p₀+26)/4*H₁-(-3*p₀/8 - 17/4)*X₁-(-3*p₀^2/4 + 5*p₀/4 + 113/4)*P₁

variable {Ω : Set V} {B₁ u : Target.Field} {Ψ : Scalar} {m : Mark Ω B₁ Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {η R p t w A J X Y B Dx Dy DDy W1 : K}
variable {p₀ t₀ w₀ A₀ J₀ X₀ Y₀ B₀ : ResidueField O}
variable (c : Dynamics2l h O η R p t w A J X Y B Dx Dy DDy W1 p₀ t₀ w₀ A₀ J₀ X₀ Y₀ B₀)

variable {P₁ H₁ G₁ X₁ O₁ S₁ dP dO dS W₀ : ResidueField O}

include c in
theorem nextO2l
    (rp : Reduces O (R*R*(rowP2k p t w A J X Y B η Dx Dy DDy)) P₁)
    (rh : Reduces O (R*R*(rowH2k p t w A J X Y B η Dx Dy DDy)) H₁)
    (rg : Reduces O (R*R*(rowG2k p t w A J X Y B η Dx Dy DDy)) G₁)
    (rx : Reduces O (R*R*(64*(Dx-dx2k p t w A X Y B η))) X₁) :
    Reduces O (R*R*(obs2k p t w A J X Y B η)) (traceO2l p₀ P₁ H₁ G₁ X₁) := by
  letI : CharZero (ResidueField O) := c.co.characteristic
  have num (i : ℕ) : Reduces O (i:K) i := by simpa only [map_natCast] using c.co.specialize (i:ℂ)
  have d := ((rg.add (((((num 3).mul c.rp).add (num 26)).div (num 4) (by norm_num)).mul rh)).sub (((((num 3).mul c.rp).neg.add (num 34).neg).div (num 8) (by norm_num)).mul rx)).sub (((((num 3).mul (c.rp.mul c.rp)).neg.add (((num 5).mul c.rp).add (num 113))).div (num 4) (by norm_num)).mul rp)
  simp only [Nat.cast_ofNat,Nat.cast_one] at d
  unfold rowP2k rowH2k rowG2k dx2k at d
  unfold traceO2l obs2k
  convert d using 1 <;> ring

end QSR.Integration.Ord.AxisField.Lower
