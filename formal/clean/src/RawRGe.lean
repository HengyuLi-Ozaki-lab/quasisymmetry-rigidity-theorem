import RowsGe

noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.FastGe
open QSR.Target QSR.LocalJet Third IsLocalRing Fast PackT Time0s EndW0r FaceZ
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 900000000
set_option maxRecDepth 350000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K}
variable {co : ConstantsIn O} {w : ResidueField O}


noncomputable def rowR : Expr68 := (.add (.add (.add (.mul (.atom 1) (.add (.mul (.atom 1) (.add (.mul (.neg (.lit 4)) (.atom 2)) (.add (.mul (.atom 3) (.pow (.atom 2) 2)) (.mul (.lit 2) (.mul (.atom 2) (.atom 5)))))) (.mul (.neg (.lit 4)) (.mul (.atom 7) (.pow (.atom 2) 2))))) (.mul (.atom 0) (.add (.mul (.atom 21) (.add (.mul (.mul (.neg (.lit 20)) (.atom 1)) (.mul (.atom 3) (.atom 15))) (.mul (.mul (.lit 16) (.atom 1)) (.mul (.atom 3) (.atom 16))))) (.add (.mul (.atom 20) (.add (.add (.mul (.atom 1) (.add (.mul (.atom 1) (.add (.neg (.lit 16)) (.add (.mul (.lit 16) (.atom 5)) (.mul (.neg (.lit 8)) (.mul (.atom 2) (.atom 3)))))) (.mul (.neg (.lit 8)) (.mul (.atom 2) (.atom 7))))) (.mul (.atom 15) (.add (.mul (.neg (.lit 12)) (.mul (.atom 1) (.atom 6))) (.mul (.mul (.lit 8) (.atom 1)) (.mul (.atom 3) (.atom 15)))))) (.add (.mul (.neg (.lit 24)) (.mul (.pow (.atom 1) 2) (.pow (.atom 20) 2))) (.mul (.mul (.neg (.lit 8)) (.atom 1)) (.mul (.atom 3) (.mul (.atom 15) (.atom 16))))))) (.mul (.mul (.neg (.lit 8)) (.atom 1)) (.mul (.atom 22) (.atom 3))))))) (.add (.mul (.atom 21) (.add (.mul (.atom 20) (.add (.mul (.neg (.lit 32)) (.mul (.atom 1) (.atom 16))) (.mul (.lit 40) (.mul (.atom 1) (.atom 15))))) (.mul (.lit 16) (.mul (.atom 1) (.atom 21))))) (.mul (.atom 15) (.add (.mul (.atom 15) (.add (.mul (.atom 1) (.add (.neg (.lit 4)) (.add (.mul (.neg (.lit 4)) (.atom 5)) (.mul (.atom 2) (.atom 3))))) (.mul (.lit 2) (.mul (.atom 2) (.atom 7))))) (.mul (.mul (.neg (.lit 6)) (.atom 1)) (.mul (.atom 2) (.atom 6))))))) (.add (.add (.mul (.pow (.atom 20) 2) (.add (.mul (.neg (.lit 8)) (.mul (.atom 1) (.pow (.atom 15) 2))) (.add (.mul (.lit 4) (.mul (.atom 2) (.pow (.atom 1) 2))) (.mul (.mul (.lit 8) (.atom 1)) (.mul (.atom 15) (.atom 16)))))) (.mul (.lit 4) (.mul (.atom 1) (.atom 17)))) (.add (.mul (.mul (.lit 12) (.atom 1)) (.mul (.atom 15) (.atom 16))) (.mul (.mul (.lit 16) (.atom 1)) (.mul (.atom 22) (.atom 20))))))

theorem rowR_test : trial rowR 1 lowerR=true := by decide +kernel

theorem rowR_small (r : Remaining) (rows : FieldRows h r) (g : Time0u.Base h O co w)
    (mt : torque h/k h ∈ O) : Reduces O (k h*source h r rowR) 0 :=
  small_reading r g mt rowR 1 (correctLower r rows) rowR_test

end QSR.Integration.Ord.AxisField.Lower.FastGe
