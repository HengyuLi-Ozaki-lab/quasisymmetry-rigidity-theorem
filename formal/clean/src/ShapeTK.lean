import DataTK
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
namespace CommonTK
open FaceZ





noncomputable def chart {F : Type} (a b l K0 p q r m0 m2 f0 f2 R Z T : F) (i : ℕ) : F :=
    if i=0 then a else
    if i=1 then b else
    if i=2 then l else
    if i=3 then K0 else
    if i=4 then p else
    if i=5 then q else
    if i=6 then r else
    if i=7 then m0 else
    if i=8 then m2 else
    if i=9 then f0 else
    if i=10 then f2 else
    if i=11 then R else
    if i=12 then Z else T

noncomputable def entry (i : ℕ) : Expr68 :=
    if i=0 then (.lit 1) else
    if i=1 then (.atom 0) else
    if i=2 then (.atom 1) else
    if i=3 then (.atom 2) else
    if i=4 then (.atom 3) else
    if i=5 then (.atom 4) else
    if i=6 then (.atom 5) else
    if i=7 then (.atom 6) else
    if i=8 then (.atom 7) else
    if i=9 then (.atom 8) else
    if i=10 then (.atom 9) else
    if i=11 then (.atom 10) else
    if i=12 then (.mul (.neg (.lit 1)) (.atom 11)) else
    if i=13 then (.lit 1) else
    if i=14 then (.atom 11) else
    if i=15 then (.mul (.lit 2) (.pow (.atom 11) 2)) else
    if i=16 then (.mul (.lit 6) (.pow (.atom 11) 3)) else
    if i=17 then (.mul (.lit 24) (.pow (.atom 11) 4)) else
    if i=18 then (.mul (.lit 120) (.pow (.atom 11) 5)) else
    if i=19 then (.atom 13) else
    if i=20 then (.atom 13) else
    if i=21 then (.mul (.atom 13) (.add (.lit 1) (.atom 11))) else
    if i=22 then (.mul (.atom 13) (.mul (.add (.lit 1) (.atom 11)) (.add (.lit 1) (.mul (.lit 2) (.atom 11))))) else
    if i=23 then (.mul (.mul (.atom 13) (.add (.lit 1) (.atom 11))) (.mul (.add (.lit 1) (.mul (.lit 2) (.atom 11))) (.add (.lit 1) (.mul (.lit 3) (.atom 11))))) else
    if i=24 then (.mul (.mul (.atom 13) (.add (.lit 1) (.atom 11))) (.mul (.add (.lit 1) (.mul (.lit 2) (.atom 11))) (.mul (.add (.lit 1) (.mul (.lit 3) (.atom 11))) (.add (.lit 1) (.mul (.lit 4) (.atom 11)))))) else (.atom 12)

noncomputable def target : Expr68 :=
    (.add (.mul (.add (.add (.add (.mul (.lit 4) (.mul (.atom 0) (.pow (.atom 11) 2))) (.mul (.lit 8) (.mul (.atom 11) (.atom 0)))) (.add (.mul (.mul (.neg (.lit 2)) (.atom 1)) (.mul (.atom 6) (.pow (.atom 11) 2))) (.add (.mul (.mul (.lit 4) (.atom 0)) (.mul (.atom 4) (.pow (.atom 11) 2))) (.mul (.mul (.lit 8) (.atom 0)) (.mul (.pow (.atom 11) 2) (.pow (.atom 13) 2)))))) (.add (.add (.mul (.mul (.lit 32) (.atom 11)) (.mul (.atom 0) (.pow (.atom 13) 2))) (.mul (.mul (.lit 40) (.atom 11)) (.mul (.atom 0) (.pow (.atom 12) 2)))) (.add (.mul (.mul (.lit 40) (.atom 0)) (.mul (.pow (.atom 11) 3) (.pow (.atom 12) 2))) (.add (.mul (.mul (.lit 80) (.atom 0)) (.mul (.pow (.atom 11) 2) (.pow (.atom 12) 2))) (.mul (.mul (.neg (.lit 1)) (.atom 0)) (.mul (.atom 1) (.mul (.atom 2) (.pow (.atom 11) 2)))))))) (.add (.add (.add (.add (.mul (.neg (.lit 12)) (.pow (.atom 0) 2)) (.mul (.lit 36) (.mul (.atom 11) (.pow (.atom 0) 2)))) (.add (.mul (.lit 392) (.mul (.pow (.atom 12) 2) (.pow (.atom 0) 2))) (.add (.mul (.lit 688) (.mul (.pow (.atom 13) 2) (.pow (.atom 0) 2))) (.mul (.mul (.neg (.lit 192)) (.atom 11)) (.mul (.atom 7) (.pow (.atom 0) 2)))))) (.add (.add (.mul (.mul (.neg (.lit 144)) (.atom 11)) (.mul (.atom 4) (.pow (.atom 0) 2))) (.mul (.mul (.neg (.lit 24)) (.atom 11)) (.mul (.pow (.atom 1) 2) (.pow (.atom 6) 2)))) (.add (.mul (.mul (.lit 72) (.atom 11)) (.mul (.atom 9) (.pow (.atom 0) 2))) (.add (.mul (.mul (.lit 316) (.atom 11)) (.mul (.pow (.atom 13) 2) (.pow (.atom 0) 2))) (.mul (.mul (.lit 1162) (.pow (.atom 11) 3)) (.mul (.pow (.atom 12) 2) (.pow (.atom 0) 2))))))) (.add (.add (.add (.mul (.mul (.lit 1832) (.atom 11)) (.mul (.pow (.atom 12) 2) (.pow (.atom 0) 2))) (.mul (.mul (.lit 2727) (.pow (.atom 11) 2)) (.mul (.pow (.atom 12) 2) (.pow (.atom 0) 2)))) (.add (.mul (.mul (.neg (.lit 24)) (.atom 11)) (.mul (.atom 0) (.mul (.atom 1) (.atom 10)))) (.add (.mul (.mul (.neg (.lit 12)) (.atom 11)) (.mul (.pow (.atom 0) 2) (.mul (.pow (.atom 1) 2) (.pow (.atom 2) 2)))) (.mul (.mul (.lit 18) (.atom 3)) (.mul (.atom 11) (.mul (.atom 1) (.pow (.atom 0) 2))))))) (.add (.add (.mul (.mul (.lit 24) (.atom 11)) (.mul (.atom 0) (.mul (.atom 1) (.atom 6)))) (.add (.mul (.mul (.lit 30) (.atom 11)) (.mul (.atom 0) (.mul (.atom 1) (.pow (.atom 5) 2)))) (.mul (.mul (.lit 42) (.atom 11)) (.mul (.atom 1) (.mul (.atom 2) (.pow (.atom 0) 2)))))) (.add (.mul (.mul (.lit 48) (.atom 11)) (.mul (.atom 0) (.mul (.atom 1) (.atom 8)))) (.add (.mul (.mul (.neg (.lit 12)) (.mul (.atom 11) (.atom 1))) (.mul (.atom 2) (.mul (.atom 4) (.pow (.atom 0) 2)))) (.mul (.mul (.lit 48) (.mul (.atom 11) (.atom 0))) (.mul (.atom 2) (.mul (.atom 6) (.pow (.atom 1) 2)))))))))) (.mul (.pow (.atom 0) 3) (.add (.add (.add (.add (.lit 192) (.add (.mul (.neg (.lit 8448)) (.pow (.atom 13) 2)) (.mul (.neg (.lit 1536)) (.pow (.atom 12) 2)))) (.add (.add (.mul (.lit 48) (.pow (.atom 11) 3)) (.mul (.lit 288) (.pow (.atom 11) 2))) (.add (.mul (.lit 432) (.atom 11)) (.mul (.neg (.lit 272704)) (.mul (.pow (.atom 11) 6) (.pow (.atom 12) 4)))))) (.add (.add (.add (.mul (.neg (.lit 199472)) (.mul (.pow (.atom 11) 3) (.pow (.atom 12) 4))) (.mul (.neg (.lit 150320)) (.mul (.pow (.atom 11) 5) (.pow (.atom 12) 4)))) (.add (.mul (.neg (.lit 138240)) (.mul (.pow (.atom 11) 7) (.pow (.atom 12) 4))) (.mul (.neg (.lit 117568)) (.mul (.pow (.atom 11) 4) (.pow (.atom 12) 4))))) (.add (.add (.mul (.neg (.lit 113440)) (.mul (.pow (.atom 11) 2) (.pow (.atom 12) 4))) (.mul (.neg (.lit 34848)) (.mul (.pow (.atom 11) 3) (.pow (.atom 12) 2)))) (.add (.mul (.neg (.lit 26976)) (.mul (.pow (.atom 11) 2) (.pow (.atom 12) 2))) (.mul (.neg (.lit 23136)) (.mul (.pow (.atom 11) 4) (.pow (.atom 12) 2))))))) (.add (.add (.add (.mul (.neg (.lit 21840)) (.mul (.atom 11) (.pow (.atom 13) 2))) (.add (.mul (.neg (.lit 19584)) (.mul (.pow (.atom 11) 2) (.pow (.atom 13) 2))) (.mul (.neg (.lit 15680)) (.mul (.atom 11) (.pow (.atom 12) 4))))) (.add (.add (.mul (.neg (.lit 10080)) (.mul (.atom 11) (.pow (.atom 12) 2))) (.mul (.neg (.lit 6720)) (.mul (.pow (.atom 11) 5) (.pow (.atom 12) 2)))) (.add (.mul (.neg (.lit 5952)) (.mul (.pow (.atom 11) 3) (.pow (.atom 13) 2))) (.mul (.lit 3216) (.mul (.pow (.atom 11) 3) (.pow (.atom 13) 4)))))) (.add (.add (.add (.mul (.lit 7680) (.mul (.atom 11) (.pow (.atom 13) 4))) (.mul (.lit 7680) (.mul (.pow (.atom 13) 2) (.pow (.atom 12) 2)))) (.add (.mul (.lit 10080) (.mul (.pow (.atom 11) 2) (.pow (.atom 13) 4))) (.mul (.mul (.neg (.lit 149088)) (.pow (.atom 11) 4)) (.mul (.pow (.atom 13) 2) (.pow (.atom 12) 2))))) (.add (.add (.mul (.mul (.neg (.lit 91968)) (.pow (.atom 11) 5)) (.mul (.pow (.atom 13) 2) (.pow (.atom 12) 2))) (.mul (.mul (.neg (.lit 19440)) (.pow (.atom 11) 3)) (.mul (.pow (.atom 13) 2) (.pow (.atom 12) 2)))) (.add (.mul (.mul (.lit 29376) (.atom 11)) (.mul (.pow (.atom 13) 2) (.pow (.atom 12) 2))) (.mul (.mul (.lit 55488) (.pow (.atom 11) 2)) (.mul (.pow (.atom 13) 2) (.pow (.atom 12) 2))))))))))

theorem certificate : equal68 entry head target=true := by decide +kernel

end CommonTK
end QSR.Integration.Ord.AxisField.Lower
