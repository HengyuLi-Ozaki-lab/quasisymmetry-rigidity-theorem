import Chart0an
import PackA0aj
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.Finite0an
open QSR.Target QSR.LocalJet Third IsLocalRing Fast PackT FaceZ Triple0ac ShearGd Cone0ag Fiber0ah
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 1800000000
set_option maxRecDepth 170000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K}
variable {s t z e i : K} {ν : ℚ} {ι : ResidueField O}



open Double0aj (tag nullA sourceA)

noncomputable def predA : Term55 := (.mul (.mul (.mul (.lit 4) (.atom 11)) (.atom 13)) (.add (.add (.sub (.mul (.neg (.lit 10)) (.atom 9)) (.mul (.lit 9) (.atom 10))) (.mul (.lit 2) (.pow (.add (.atom 9) (.atom 10)) 2))) (.lit 10)))
noncomputable def residualA {F : Type} [Field F] (ρ : ℕ → F) := (((4*(ρ 11))*(ρ 13))*(((((-10)*(ρ 9))-(9*(ρ 10)))+(2*(((ρ 9)+(ρ 10))^2)))+10))

theorem reA : fitsAt 4 nullA.re=true := by decide +kernel
theorem imA : fitsAt 4 nullA.im=true := by decide +kernel
theorem evalA : zeroCheck ((runCode predA).plus (atRow 4 nullA).neg)=true :=
  by decide +kernel
theorem observeA (r : Remaining) (rows : FieldRows h r) (rot : Rotation h i)
    {ρ : ℕ → ResidueField O}
    (g : Table O s t z (tag h r i) ρ) (ri : Reduces O i (ρ 13)) : residualA ρ=0 := by
  have x0 := readRow g ri (sourceA r rows rot) reA imA predA evalA
  change (((((4:ℕ):ResidueField O)*(ρ 11))*(ρ 13))*(((((-((10:ℕ):ResidueField O))*(ρ 9))-(((9:ℕ):ResidueField O)*(ρ 10)))+(((2:ℕ):ResidueField O)*(((ρ 9)+(ρ 10))^2)))+((10:ℕ):ResidueField O)))=0 at x0
  simpa only [residualA,Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat] using x0

end QSR.Integration.Ord.AxisField.Lower.Finite0an
