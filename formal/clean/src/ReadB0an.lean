import Chart0an
import PackB0aj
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



open Double0aj (tag nullB sourceB)

noncomputable def predB : Term55 := (.mul (.mul (.mul (.lit 16) (.atom 11)) (.atom 2)) (.sub (.sub (.add (.add (.sub (.add (.sub (.mul (.lit 130) (.atom 9)) (.pow (.atom 10) 2)) (.mul (.mul (.lit 2) (.atom 10)) (.pow (.add (.atom 9) (.atom 10)) 2))) (.mul (.atom 10) (.add (.mul (.lit 13) (.atom 9)) (.mul (.lit 13) (.atom 10))))) (.mul (.lit 156) (.atom 10))) (.mul (.lit 4) (.pow (.add (.atom 9) (.atom 10)) 3))) (.mul (.lit 40) (.pow (.add (.atom 9) (.atom 10)) 2))) (.lit 144)))
noncomputable def residualB {F : Type} [Field F] (ρ : ℕ → F) := (((16*(ρ 11))*(ρ 2))*((((((((130*(ρ 9))-((ρ 10)^2))+((2*(ρ 10))*(((ρ 9)+(ρ 10))^2)))-((ρ 10)*((13*(ρ 9))+(13*(ρ 10)))))+(156*(ρ 10)))+(4*(((ρ 9)+(ρ 10))^3)))-(40*(((ρ 9)+(ρ 10))^2)))-144))

theorem reB : fitsAt 5 nullB.re=true := by decide +kernel
theorem imB : fitsAt 5 nullB.im=true := by decide +kernel
theorem evalB : zeroCheck ((runCode predB).plus (atRow 5 nullB).neg)=true :=
  by decide +kernel
theorem observeB (r : Remaining) (rows : FieldRows h r) (rot : Rotation h i)
    {ρ : ℕ → ResidueField O}
    (g : Table O s t z (tag h r i) ρ) (ri : Reduces O i (ρ 13)) : residualB ρ=0 := by
  have x0 := readRow g ri (sourceB r rows rot) reB imB predB evalB
  change (((((16:ℕ):ResidueField O)*(ρ 11))*(ρ 2))*((((((((((130:ℕ):ResidueField O)*(ρ 9))-((ρ 10)^2))+((((2:ℕ):ResidueField O)*(ρ 10))*(((ρ 9)+(ρ 10))^2)))-((ρ 10)*((((13:ℕ):ResidueField O)*(ρ 9))+(((13:ℕ):ResidueField O)*(ρ 10)))))+(((156:ℕ):ResidueField O)*(ρ 10)))+(((4:ℕ):ResidueField O)*(((ρ 9)+(ρ 10))^3)))-(((40:ℕ):ResidueField O)*(((ρ 9)+(ρ 10))^2)))-((144:ℕ):ResidueField O)))=0 at x0
  simpa only [residualB,Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat] using x0

end QSR.Integration.Ord.AxisField.Lower.Finite0an
