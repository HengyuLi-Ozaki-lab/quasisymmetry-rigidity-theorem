import Chart0aj
import PackB0aj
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


noncomputable def predB3 : Term55 := (.add (.mul (.atom 11) (.add (.add (.mul (.lit 2304) (.atom 2)) (.mul (.atom 9) (.add (.add (.mul (.neg (.lit 2080)) (.atom 2)) (.mul (.atom 9) (.add (.add (.mul (.lit 640) (.atom 2)) (.mul (.atom 9) (.sub (.mul (.mul (.lit 64) (.atom 2)) (.atom 10)) (.mul (.lit 64) (.atom 2))))) (.mul (.atom 10) (.sub (.mul (.mul (.lit 224) (.atom 2)) (.atom 10)) (.mul (.lit 864) (.atom 2))))))) (.mul (.atom 10) (.add (.mul (.lit 3568) (.atom 2)) (.mul (.atom 10) (.sub (.mul (.mul (.lit 256) (.atom 2)) (.atom 10)) (.mul (.lit 1744) (.atom 2))))))))) (.mul (.atom 10) (.add (.mul (.neg (.lit 4800)) (.atom 2)) (.mul (.atom 10) (.add (.mul (.lit 3360) (.atom 2)) (.mul (.atom 10) (.sub (.mul (.mul (.lit 96) (.atom 2)) (.atom 10)) (.mul (.lit 960) (.atom 2)))))))))) (.mul (.atom 12) (.add (.mul (.atom 2) (.sub (.mul (.atom 2) (.sub (.mul (.mul (.lit 64) (.atom 13)) (.atom 6)) (.mul (.lit 64) (.atom 13)))) (.mul (.mul (.mul (.lit 32) (.atom 3)) (.atom 13)) (.atom 8)))) (.mul (.atom 10) (.add (.mul (.atom 2) (.add (.mul (.atom 2) (.add (.mul (.mul (.neg (.lit 192)) (.atom 13)) (.atom 6)) (.mul (.lit 176) (.atom 13)))) (.mul (.mul (.mul (.lit 96) (.atom 3)) (.atom 13)) (.atom 8)))) (.mul (.atom 10) (.add (.mul (.mul (.mul (.neg (.lit 48)) (.pow (.atom 2) 2)) (.atom 13)) (.atom 10)) (.mul (.atom 2) (.sub (.mul (.atom 2) (.sub (.mul (.mul (.lit 128) (.atom 13)) (.atom 6)) (.mul (.lit 64) (.atom 13)))) (.mul (.mul (.mul (.lit 64) (.atom 3)) (.atom 13)) (.atom 8)))))))))))
noncomputable def residualB3 {F : Type} [Field F] (ρ : ℕ → F) := (((ρ 11)*(((2304*(ρ 2))+((ρ 9)*((((-2080)*(ρ 2))+((ρ 9)*(((640*(ρ 2))+((ρ 9)*(((64*(ρ 2))*(ρ 10))-(64*(ρ 2)))))+((ρ 10)*(((224*(ρ 2))*(ρ 10))-(864*(ρ 2)))))))+((ρ 10)*((3568*(ρ 2))+((ρ 10)*(((256*(ρ 2))*(ρ 10))-(1744*(ρ 2)))))))))+((ρ 10)*(((-4800)*(ρ 2))+((ρ 10)*((3360*(ρ 2))+((ρ 10)*(((96*(ρ 2))*(ρ 10))-(960*(ρ 2))))))))))+((ρ 12)*(((ρ 2)*(((ρ 2)*(((64*(ρ 13))*(ρ 6))-(64*(ρ 13))))-(((32*(ρ 3))*(ρ 13))*(ρ 8))))+((ρ 10)*(((ρ 2)*(((ρ 2)*((((-192)*(ρ 13))*(ρ 6))+(176*(ρ 13))))+(((96*(ρ 3))*(ρ 13))*(ρ 8))))+((ρ 10)*(((((-48)*((ρ 2)^2))*(ρ 13))*(ρ 10))+((ρ 2)*(((ρ 2)*(((128*(ρ 13))*(ρ 6))-(64*(ρ 13))))-(((64*(ρ 3))*(ρ 13))*(ρ 8)))))))))))

theorem reB3 : fitsAt 3 6 nullB.re=true := by decide +kernel
theorem imB3 : fitsAt 3 6 nullB.im=true := by decide +kernel
theorem evalB3 : zeroCheck ((runCode predB3).plus (atRow 3 6 nullB).neg)=true :=
  by decide +kernel
theorem observeB3 (r : Remaining) (rows : FieldRows h r) (rot : Rotation h i)
    {ρ : ℕ → ResidueField O}
    (g : Table O s t z 3 (tag h r i) ρ) (ri : Reduces O i (ρ 13)) : residualB3 ρ=0 := by
  have x0 := readRow g ri (sourceB r rows rot) reB3 imB3 predB3 evalB3
  change (((ρ 11)*(((((2304:ℕ):ResidueField O)*(ρ 2))+((ρ 9)*((((-((2080:ℕ):ResidueField O))*(ρ 2))+((ρ 9)*(((((640:ℕ):ResidueField O)*(ρ 2))+((ρ 9)*(((((64:ℕ):ResidueField O)*(ρ 2))*(ρ 10))-(((64:ℕ):ResidueField O)*(ρ 2)))))+((ρ 10)*(((((224:ℕ):ResidueField O)*(ρ 2))*(ρ 10))-(((864:ℕ):ResidueField O)*(ρ 2)))))))+((ρ 10)*((((3568:ℕ):ResidueField O)*(ρ 2))+((ρ 10)*(((((256:ℕ):ResidueField O)*(ρ 2))*(ρ 10))-(((1744:ℕ):ResidueField O)*(ρ 2)))))))))+((ρ 10)*(((-((4800:ℕ):ResidueField O))*(ρ 2))+((ρ 10)*((((3360:ℕ):ResidueField O)*(ρ 2))+((ρ 10)*(((((96:ℕ):ResidueField O)*(ρ 2))*(ρ 10))-(((960:ℕ):ResidueField O)*(ρ 2))))))))))+((ρ 12)*(((ρ 2)*(((ρ 2)*(((((64:ℕ):ResidueField O)*(ρ 13))*(ρ 6))-(((64:ℕ):ResidueField O)*(ρ 13))))-(((((32:ℕ):ResidueField O)*(ρ 3))*(ρ 13))*(ρ 8))))+((ρ 10)*(((ρ 2)*(((ρ 2)*((((-((192:ℕ):ResidueField O))*(ρ 13))*(ρ 6))+(((176:ℕ):ResidueField O)*(ρ 13))))+(((((96:ℕ):ResidueField O)*(ρ 3))*(ρ 13))*(ρ 8))))+((ρ 10)*(((((-((48:ℕ):ResidueField O))*((ρ 2)^2))*(ρ 13))*(ρ 10))+((ρ 2)*(((ρ 2)*(((((128:ℕ):ResidueField O)*(ρ 13))*(ρ 6))-(((64:ℕ):ResidueField O)*(ρ 13))))-(((((64:ℕ):ResidueField O)*(ρ 3))*(ρ 13))*(ρ 8)))))))))))=0 at x0
  simpa only [residualB3,Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat] using x0

end QSR.Integration.Ord.AxisField.Lower.Double0aj
