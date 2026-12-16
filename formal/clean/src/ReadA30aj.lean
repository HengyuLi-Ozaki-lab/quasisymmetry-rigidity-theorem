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


noncomputable def predA3 : Term55 := (.add (.mul (.atom 11) (.add (.add (.mul (.neg (.lit 40)) (.atom 13)) (.mul (.atom 9) (.add (.add (.mul (.lit 40) (.atom 13)) (.mul (.atom 9) (.sub (.mul (.mul (.lit 8) (.atom 13)) (.atom 10)) (.mul (.lit 8) (.atom 13))))) (.mul (.atom 10) (.sub (.mul (.mul (.lit 16) (.atom 13)) (.atom 10)) (.mul (.lit 56) (.atom 13))))))) (.mul (.atom 10) (.add (.mul (.lit 76) (.atom 13)) (.mul (.atom 10) (.sub (.mul (.mul (.lit 8) (.atom 13)) (.atom 10)) (.mul (.lit 44) (.atom 13)))))))) (.mul (.atom 12) (.add (.mul (.neg (.lit 6)) (.atom 2)) (.mul (.atom 10) (.add (.add (.mul (.mul (.lit 4) (.atom 2)) (.atom 10)) (.mul (.atom 2) (.sub (.lit 10) (.mul (.lit 8) (.atom 6))))) (.mul (.mul (.lit 4) (.atom 3)) (.atom 8)))))))
noncomputable def residualA3 {F : Type} [Field F] (ρ : ℕ → F) := (((ρ 11)*((((-40)*(ρ 13))+((ρ 9)*(((40*(ρ 13))+((ρ 9)*(((8*(ρ 13))*(ρ 10))-(8*(ρ 13)))))+((ρ 10)*(((16*(ρ 13))*(ρ 10))-(56*(ρ 13)))))))+((ρ 10)*((76*(ρ 13))+((ρ 10)*(((8*(ρ 13))*(ρ 10))-(44*(ρ 13))))))))+((ρ 12)*(((-6)*(ρ 2))+((ρ 10)*((((4*(ρ 2))*(ρ 10))+((ρ 2)*(10-(8*(ρ 6)))))+((4*(ρ 3))*(ρ 8)))))))

theorem reA3 : fitsAt 3 5 nullA.re=true := by decide +kernel
theorem imA3 : fitsAt 3 5 nullA.im=true := by decide +kernel
theorem evalA3 : zeroCheck ((runCode predA3).plus (atRow 3 5 nullA).neg)=true :=
  by decide +kernel
theorem observeA3 (r : Remaining) (rows : FieldRows h r) (rot : Rotation h i)
    {ρ : ℕ → ResidueField O}
    (g : Table O s t z 3 (tag h r i) ρ) (ri : Reduces O i (ρ 13)) : residualA3 ρ=0 := by
  have x0 := readRow g ri (sourceA r rows rot) reA3 imA3 predA3 evalA3
  change (((ρ 11)*((((-((40:ℕ):ResidueField O))*(ρ 13))+((ρ 9)*(((((40:ℕ):ResidueField O)*(ρ 13))+((ρ 9)*(((((8:ℕ):ResidueField O)*(ρ 13))*(ρ 10))-(((8:ℕ):ResidueField O)*(ρ 13)))))+((ρ 10)*(((((16:ℕ):ResidueField O)*(ρ 13))*(ρ 10))-(((56:ℕ):ResidueField O)*(ρ 13)))))))+((ρ 10)*((((76:ℕ):ResidueField O)*(ρ 13))+((ρ 10)*(((((8:ℕ):ResidueField O)*(ρ 13))*(ρ 10))-(((44:ℕ):ResidueField O)*(ρ 13))))))))+((ρ 12)*(((-((6:ℕ):ResidueField O))*(ρ 2))+((ρ 10)*((((((4:ℕ):ResidueField O)*(ρ 2))*(ρ 10))+((ρ 2)*(((10:ℕ):ResidueField O)-(((8:ℕ):ResidueField O)*(ρ 6)))))+((((4:ℕ):ResidueField O)*(ρ 3))*(ρ 8)))))))=0 at x0
  simpa only [residualA3,Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat] using x0

end QSR.Integration.Ord.AxisField.Lower.Double0aj
