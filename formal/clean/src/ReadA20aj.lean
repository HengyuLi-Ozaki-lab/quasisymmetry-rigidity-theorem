import Chart0aj
import PackA0aj
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.Double0aj
open QSR.Target QSR.LocalJet Third IsLocalRing Fast PackT FaceZ Triple0ac ShearGd Cone0ag Fiber0ah
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 1800000000
set_option maxRecDepth 170000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K}
variable {s t z e i : K} {ν : ℚ} {ι : ResidueField O}


noncomputable def predA2 : Term55 := (.add (.mul (.atom 11) (.add (.add (.mul (.neg (.lit 40)) (.atom 13)) (.mul (.atom 9) (.add (.add (.mul (.lit 40) (.atom 13)) (.mul (.atom 9) (.sub (.mul (.mul (.lit 8) (.atom 13)) (.atom 10)) (.mul (.lit 8) (.atom 13))))) (.mul (.atom 10) (.sub (.mul (.mul (.lit 16) (.atom 13)) (.atom 10)) (.mul (.lit 56) (.atom 13))))))) (.mul (.atom 10) (.add (.mul (.lit 76) (.atom 13)) (.mul (.atom 10) (.sub (.mul (.mul (.lit 8) (.atom 13)) (.atom 10)) (.mul (.lit 44) (.atom 13)))))))) (.mul (.atom 12) (.add (.sub (.mul (.atom 13) (.pow (.atom 4) 2)) (.mul (.lit 6) (.atom 7))) (.mul (.atom 10) (.add (.mul (.neg (.atom 13)) (.pow (.atom 4) 2)) (.mul (.lit 6) (.atom 7)))))))
noncomputable def residualA2 {F : Type} [Field F] (ρ : ℕ → F) := (((ρ 11)*((((-40)*(ρ 13))+((ρ 9)*(((40*(ρ 13))+((ρ 9)*(((8*(ρ 13))*(ρ 10))-(8*(ρ 13)))))+((ρ 10)*(((16*(ρ 13))*(ρ 10))-(56*(ρ 13)))))))+((ρ 10)*((76*(ρ 13))+((ρ 10)*(((8*(ρ 13))*(ρ 10))-(44*(ρ 13))))))))+((ρ 12)*((((ρ 13)*((ρ 4)^2))-(6*(ρ 7)))+((ρ 10)*(((-(ρ 13))*((ρ 4)^2))+(6*(ρ 7)))))))

theorem reA2 : fitsAt 2 5 nullA.re=true := by decide +kernel
theorem imA2 : fitsAt 2 5 nullA.im=true := by decide +kernel
theorem evalA2 : zeroCheck ((runCode predA2).plus (atRow 2 5 nullA).neg)=true :=
  by decide +kernel
theorem observeA2 (r : Remaining) (rows : FieldRows h r) (rot : Rotation h i)
    {ρ : ℕ → ResidueField O}
    (g : Table O s t z 2 (tag h r i) ρ) (ri : Reduces O i (ρ 13)) : residualA2 ρ=0 := by
  have x0 := readRow g ri (sourceA r rows rot) reA2 imA2 predA2 evalA2
  change (((ρ 11)*((((-((40:ℕ):ResidueField O))*(ρ 13))+((ρ 9)*(((((40:ℕ):ResidueField O)*(ρ 13))+((ρ 9)*(((((8:ℕ):ResidueField O)*(ρ 13))*(ρ 10))-(((8:ℕ):ResidueField O)*(ρ 13)))))+((ρ 10)*(((((16:ℕ):ResidueField O)*(ρ 13))*(ρ 10))-(((56:ℕ):ResidueField O)*(ρ 13)))))))+((ρ 10)*((((76:ℕ):ResidueField O)*(ρ 13))+((ρ 10)*(((((8:ℕ):ResidueField O)*(ρ 13))*(ρ 10))-(((44:ℕ):ResidueField O)*(ρ 13))))))))+((ρ 12)*((((ρ 13)*((ρ 4)^2))-(((6:ℕ):ResidueField O)*(ρ 7)))+((ρ 10)*(((-(ρ 13))*((ρ 4)^2))+(((6:ℕ):ResidueField O)*(ρ 7)))))))=0 at x0
  simpa only [residualA2,Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat] using x0

end QSR.Integration.Ord.AxisField.Lower.Double0aj
