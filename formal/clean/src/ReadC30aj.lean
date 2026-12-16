import Chart0aj
import PackC0aj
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


noncomputable def predC3 : Term55 := (.add (.mul (.atom 11) (.add (.add (.mul (.neg (.lit 25920)) (.atom 2)) (.mul (.atom 9) (.add (.add (.mul (.lit 11808) (.atom 2)) (.mul (.atom 9) (.add (.add (.mul (.lit 192) (.atom 2)) (.mul (.atom 9) (.add (.add (.mul (.neg (.lit 768)) (.atom 2)) (.mul (.atom 9) (.add (.mul (.mul (.neg (.lit 96)) (.atom 2)) (.atom 10)) (.mul (.lit 96) (.atom 2))))) (.mul (.atom 10) (.add (.mul (.mul (.neg (.lit 384)) (.atom 2)) (.atom 10)) (.mul (.lit 1152) (.atom 2))))))) (.mul (.atom 10) (.add (.mul (.neg (.lit 1872)) (.atom 2)) (.mul (.atom 10) (.add (.mul (.mul (.neg (.lit 480)) (.atom 2)) (.atom 10)) (.mul (.lit 2160) (.atom 2))))))))) (.mul (.atom 10) (.add (.mul (.neg (.lit 17904)) (.atom 2)) (.mul (.atom 10) (.add (.mul (.lit 6096) (.atom 2)) (.mul (.atom 10) (.add (.mul (.mul (.neg (.lit 192)) (.atom 2)) (.atom 10)) (.mul (.lit 192) (.atom 2))))))))))) (.mul (.atom 10) (.add (.mul (.lit 52704) (.atom 2)) (.mul (.atom 10) (.add (.mul (.neg (.lit 35424)) (.atom 2)) (.mul (.atom 10) (.add (.mul (.mul (.neg (.lit 864)) (.atom 2)) (.atom 10)) (.mul (.lit 9504) (.atom 2)))))))))) (.mul (.atom 12) (.add (.mul (.atom 2) (.add (.mul (.atom 2) (.add (.mul (.mul (.neg (.lit 576)) (.atom 13)) (.atom 6)) (.mul (.lit 480) (.atom 13)))) (.mul (.mul (.mul (.lit 288) (.atom 3)) (.atom 13)) (.atom 8)))) (.mul (.atom 10) (.add (.mul (.atom 2) (.sub (.mul (.atom 2) (.sub (.mul (.mul (.lit 2016) (.atom 13)) (.atom 6)) (.mul (.lit 624) (.atom 13)))) (.mul (.mul (.mul (.lit 1008) (.atom 3)) (.atom 13)) (.atom 8)))) (.mul (.atom 10) (.add (.mul (.mul (.mul (.lit 624) (.pow (.atom 2) 2)) (.atom 13)) (.atom 10)) (.mul (.atom 2) (.add (.mul (.atom 2) (.sub (.mul (.mul (.neg (.lit 864)) (.atom 13)) (.atom 6)) (.mul (.lit 1056) (.atom 13)))) (.mul (.mul (.mul (.lit 432) (.atom 3)) (.atom 13)) (.atom 8)))))))))))
noncomputable def residualC3 {F : Type} [Field F] (ρ : ℕ → F) := (((ρ 11)*((((-25920)*(ρ 2))+((ρ 9)*(((11808*(ρ 2))+((ρ 9)*(((192*(ρ 2))+((ρ 9)*((((-768)*(ρ 2))+((ρ 9)*((((-96)*(ρ 2))*(ρ 10))+(96*(ρ 2)))))+((ρ 10)*((((-384)*(ρ 2))*(ρ 10))+(1152*(ρ 2)))))))+((ρ 10)*(((-1872)*(ρ 2))+((ρ 10)*((((-480)*(ρ 2))*(ρ 10))+(2160*(ρ 2)))))))))+((ρ 10)*(((-17904)*(ρ 2))+((ρ 10)*((6096*(ρ 2))+((ρ 10)*((((-192)*(ρ 2))*(ρ 10))+(192*(ρ 2)))))))))))+((ρ 10)*((52704*(ρ 2))+((ρ 10)*(((-35424)*(ρ 2))+((ρ 10)*((((-864)*(ρ 2))*(ρ 10))+(9504*(ρ 2))))))))))+((ρ 12)*(((ρ 2)*(((ρ 2)*((((-576)*(ρ 13))*(ρ 6))+(480*(ρ 13))))+(((288*(ρ 3))*(ρ 13))*(ρ 8))))+((ρ 10)*(((ρ 2)*(((ρ 2)*(((2016*(ρ 13))*(ρ 6))-(624*(ρ 13))))-(((1008*(ρ 3))*(ρ 13))*(ρ 8))))+((ρ 10)*((((624*((ρ 2)^2))*(ρ 13))*(ρ 10))+((ρ 2)*(((ρ 2)*((((-864)*(ρ 13))*(ρ 6))-(1056*(ρ 13))))+(((432*(ρ 3))*(ρ 13))*(ρ 8)))))))))))

theorem reC3 : fitsAt 3 8 nullC.re=true := by decide +kernel
theorem imC3 : fitsAt 3 8 nullC.im=true := by decide +kernel
theorem evalC3 : zeroCheck ((runCode predC3).plus (atRow 3 8 nullC).neg)=true :=
  by decide +kernel
theorem observeC3 (r : Remaining) (rows : FieldRows h r) (rot : Rotation h i)
    {ρ : ℕ → ResidueField O}
    (g : Table O s t z 3 (tag h r i) ρ) (ri : Reduces O i (ρ 13)) : residualC3 ρ=0 := by
  have x0 := readRow g ri (sourceC r rows rot) reC3 imC3 predC3 evalC3
  change (((ρ 11)*((((-((25920:ℕ):ResidueField O))*(ρ 2))+((ρ 9)*(((((11808:ℕ):ResidueField O)*(ρ 2))+((ρ 9)*(((((192:ℕ):ResidueField O)*(ρ 2))+((ρ 9)*((((-((768:ℕ):ResidueField O))*(ρ 2))+((ρ 9)*((((-((96:ℕ):ResidueField O))*(ρ 2))*(ρ 10))+(((96:ℕ):ResidueField O)*(ρ 2)))))+((ρ 10)*((((-((384:ℕ):ResidueField O))*(ρ 2))*(ρ 10))+(((1152:ℕ):ResidueField O)*(ρ 2)))))))+((ρ 10)*(((-((1872:ℕ):ResidueField O))*(ρ 2))+((ρ 10)*((((-((480:ℕ):ResidueField O))*(ρ 2))*(ρ 10))+(((2160:ℕ):ResidueField O)*(ρ 2)))))))))+((ρ 10)*(((-((17904:ℕ):ResidueField O))*(ρ 2))+((ρ 10)*((((6096:ℕ):ResidueField O)*(ρ 2))+((ρ 10)*((((-((192:ℕ):ResidueField O))*(ρ 2))*(ρ 10))+(((192:ℕ):ResidueField O)*(ρ 2)))))))))))+((ρ 10)*((((52704:ℕ):ResidueField O)*(ρ 2))+((ρ 10)*(((-((35424:ℕ):ResidueField O))*(ρ 2))+((ρ 10)*((((-((864:ℕ):ResidueField O))*(ρ 2))*(ρ 10))+(((9504:ℕ):ResidueField O)*(ρ 2))))))))))+((ρ 12)*(((ρ 2)*(((ρ 2)*((((-((576:ℕ):ResidueField O))*(ρ 13))*(ρ 6))+(((480:ℕ):ResidueField O)*(ρ 13))))+(((((288:ℕ):ResidueField O)*(ρ 3))*(ρ 13))*(ρ 8))))+((ρ 10)*(((ρ 2)*(((ρ 2)*(((((2016:ℕ):ResidueField O)*(ρ 13))*(ρ 6))-(((624:ℕ):ResidueField O)*(ρ 13))))-(((((1008:ℕ):ResidueField O)*(ρ 3))*(ρ 13))*(ρ 8))))+((ρ 10)*((((((624:ℕ):ResidueField O)*((ρ 2)^2))*(ρ 13))*(ρ 10))+((ρ 2)*(((ρ 2)*((((-((864:ℕ):ResidueField O))*(ρ 13))*(ρ 6))-(((1056:ℕ):ResidueField O)*(ρ 13))))+(((((432:ℕ):ResidueField O)*(ρ 3))*(ρ 13))*(ρ 8)))))))))))=0 at x0
  simpa only [residualC3,Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat] using x0

end QSR.Integration.Ord.AxisField.Lower.Double0aj
