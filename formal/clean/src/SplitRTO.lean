import SheetTO
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast PackT
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 720000000
set_option maxRecDepth 200000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {e : K}
namespace CommonTO
open FaceZ





open CommonTL Time0s Time0t CommonTN
noncomputable def colR2 : Expr68 := (.mul (.mul (.lit 8) (.pow (.atom 0) 3)) (.mul (.add (.atom 2) (.add (.mul (.neg (.lit 4)) (.atom 17)) (.mul (.lit 2) (.atom 15)))) (.add (.atom 2) (.add (.mul (.neg (.lit 2)) (.atom 17)) (.mul (.neg (.lit 2)) (.atom 15))))))
noncomputable def colR3 : Expr68 := (.mul (.lit 4) (.mul (.pow (.atom 0) 2) (.add (.add (.add (.mul (.neg (.lit 6)) (.pow (.atom 15) 3)) (.mul (.neg (.lit 2)) (.atom 0))) (.add (.mul (.neg (.lit 4)) (.mul (.atom 17) (.pow (.atom 15) 2))) (.add (.mul (.neg (.lit 4)) (.mul (.atom 1) (.atom 6))) (.mul (.neg (.lit 2)) (.mul (.atom 15) (.pow (.atom 2) 2)))))) (.add (.add (.mul (.lit 7) (.mul (.atom 2) (.pow (.atom 15) 2))) (.add (.mul (.lit 8) (.mul (.atom 0) (.atom 4))) (.mul (.lit 80) (.mul (.atom 0) (.atom 16))))) (.add (.mul (.mul (.lit 4) (.atom 17)) (.mul (.atom 0) (.atom 1))) (.add (.mul (.mul (.lit 4) (.atom 17)) (.mul (.atom 15) (.atom 2))) (.mul (.mul (.lit 12) (.atom 0)) (.mul (.atom 1) (.atom 15)))))))))
noncomputable def colR4 : Expr68 := (.mul (.neg (.lit 1)) (.mul (.atom 0) (.add (.add (.add (.add (.mul (.neg (.lit 14)) (.mul (.atom 0) (.atom 2))) (.mul (.lit 2) (.mul (.atom 3) (.atom 0)))) (.add (.mul (.lit 16) (.mul (.atom 0) (.atom 15))) (.mul (.lit 20) (.mul (.atom 17) (.atom 0))))) (.add (.add (.mul (.lit 80) (.mul (.pow (.atom 0) 2) (.pow (.atom 1) 2))) (.mul (.mul (.neg (.lit 48)) (.atom 0)) (.mul (.atom 15) (.atom 16)))) (.add (.mul (.mul (.neg (.lit 20)) (.atom 0)) (.mul (.atom 1) (.pow (.atom 15) 2))) (.add (.mul (.mul (.neg (.lit 16)) (.atom 0)) (.mul (.atom 15) (.atom 4))) (.mul (.mul (.neg (.lit 4)) (.atom 1)) (.mul (.atom 2) (.atom 6))))))) (.add (.add (.add (.mul (.mul (.neg (.lit 2)) (.atom 17)) (.mul (.atom 1) (.atom 6))) (.mul (.mul (.neg (.lit 2)) (.atom 0)) (.mul (.atom 1) (.pow (.atom 2) 2)))) (.add (.mul (.mul (.lit 4) (.atom 17)) (.mul (.atom 0) (.atom 4))) (.mul (.mul (.lit 8) (.atom 0)) (.mul (.atom 2) (.atom 4))))) (.add (.add (.mul (.mul (.lit 8) (.atom 1)) (.mul (.atom 15) (.atom 6))) (.mul (.mul (.lit 56) (.atom 0)) (.mul (.atom 2) (.atom 16)))) (.add (.mul (.mul (.lit 160) (.atom 17)) (.mul (.atom 0) (.atom 16))) (.add (.mul (.mul (.neg (.lit 1)) (.atom 17)) (.mul (.atom 0) (.mul (.atom 1) (.atom 2)))) (.mul (.mul (.lit 24) (.atom 0)) (.mul (.atom 1) (.mul (.atom 15) (.atom 2)))))))))))
noncomputable def colR5 : Expr68 := (.mul (.lit 2) (.mul (.atom 0) (.add (.add (.mul (.neg (.lit 8)) (.mul (.atom 16) (.pow (.atom 15) 2))) (.add (.mul (.neg (.lit 3)) (.mul (.atom 6) (.pow (.atom 1) 2))) (.mul (.lit 6) (.mul (.atom 0) (.atom 1))))) (.add (.mul (.mul (.lit 3) (.atom 0)) (.mul (.atom 1) (.atom 4))) (.add (.mul (.mul (.lit 8) (.atom 15)) (.mul (.atom 2) (.atom 16))) (.mul (.mul (.lit 152) (.atom 0)) (.mul (.atom 1) (.atom 16))))))))
noncomputable def colR6 : Expr68 := (.mul (.neg (.lit 1)) (.mul (.atom 16) (.add (.add (.mul (.lit 12) (.atom 0)) (.mul (.neg (.lit 2)) (.mul (.atom 1) (.atom 6)))) (.add (.mul (.lit 4) (.mul (.atom 0) (.atom 4))) (.add (.mul (.lit 160) (.mul (.atom 0) (.atom 16))) (.mul (.mul (.neg (.lit 1)) (.atom 0)) (.mul (.atom 1) (.atom 2))))))))
noncomputable def colR7 : Expr68 := (.lit 0)
noncomputable def quotR : Expr68 := (.add (.add (.add (.mul (.neg (.lit 32)) (.pow (.atom 0) 3)) (.add (.mul (.neg (.lit 128)) (.mul (.atom 0) (.pow (.atom 19) 2))) (.mul (.neg (.lit 16)) (.mul (.atom 0) (.pow (.atom 18) 3))))) (.add (.mul (.mul (.neg (.lit 176)) (.atom 0)) (.mul (.atom 16) (.pow (.atom 18) 3))) (.add (.mul (.mul (.neg (.lit 24)) (.atom 18)) (.mul (.atom 15) (.pow (.atom 0) 2))) (.mul (.mul (.neg (.lit 20)) (.atom 18)) (.mul (.atom 2) (.pow (.atom 0) 2)))))) (.add (.add (.mul (.mul (.neg (.lit 16)) (.atom 0)) (.mul (.pow (.atom 18) 2) (.pow (.atom 15) 2))) (.add (.mul (.mul (.neg (.lit 4)) (.atom 0)) (.mul (.atom 4) (.pow (.atom 18) 3))) (.mul (.mul (.lit 2) (.atom 1)) (.mul (.atom 6) (.pow (.atom 18) 3))))) (.add (.add (.mul (.mul (.lit 48) (.atom 18)) (.mul (.atom 17) (.pow (.atom 0) 2))) (.mul (.mul (.lit 96) (.atom 1)) (.mul (.pow (.atom 18) 2) (.pow (.atom 0) 2)))) (.add (.mul (.mul (.atom 0) (.atom 1)) (.mul (.atom 2) (.pow (.atom 18) 3))) (.mul (.mul (.lit 16) (.atom 0)) (.mul (.atom 15) (.mul (.atom 2) (.pow (.atom 18) 2))))))))

noncomputable def horR : Expr68 := (.add (fixed colR2) (.mul (.atom 18) (.add (fixed colR3) (.mul (.atom 18) (.add (fixed colR4) (.mul (.atom 18) (.add (fixed colR5) (.mul (.atom 18) (.add (fixed colR6) (.mul (.atom 18) (fixed colR7)))))))))))
noncomputable def splitR : Expr68 :=
  .add (.add (.mul quotR transfer) (.lit 0)) (.mul (.pow (.atom 18) 2) horR)

theorem checkR : equal68 plug regR splitR=true := by decide +kernel

end CommonTO
end QSR.Integration.Ord.AxisField.Lower
