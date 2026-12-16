import FinalTN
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

noncomputable def coord (i : ℕ) : Term55 :=
    if i=0 then (.pow (.atom 0) 2) else
    if i=1 then (.atom 2) else
    if i=2 then (.atom 3) else
    if i=3 then (.atom 4) else
    if i=4 then (.atom 5) else
    if i=5 then (.atom 6) else
    if i=6 then (.atom 7) else
    if i=7 then (.atom 8) else
    if i=8 then (.atom 9) else
    if i=9 then (.atom 10) else
    if i=10 then (.atom 11) else
    if i=11 then (.atom 12) else
    if i=12 then (.atom 13) else
    if i=13 then (.atom 14) else
    if i=14 then (.atom 15) else
    if i=15 then (.atom 16) else
    if i=16 then (.mul (.pow (.pow (.atom 0) 2) 1) (.atom 41)) else
    if i=17 then (.mul (.pow (.pow (.atom 0) 2) 1) (.atom 42)) else
    if i=18 then (.mul (.pow (.pow (.atom 0) 2) 2) (.atom 43)) else
    if i=19 then (.mul (.pow (.pow (.atom 0) 2) 3) (.atom 44)) else
    if i=20 then (.mul (.pow (.pow (.atom 0) 2) 4) (.atom 45)) else
    if i=21 then (.mul (.pow (.pow (.atom 0) 2) 1) (.atom 52)) else
    if i=22 then (.mul (.pow (.pow (.atom 0) 2) 2) (.atom 53)) else
    if i=23 then (.mul (.pow (.pow (.atom 0) 2) 3) (.atom 54)) else
    if i=24 then (.mul (.pow (.pow (.atom 0) 2) 4) (.atom 55)) else (.lit 0)

theorem reg_read (r : Remaining) (p : Expr68) :
    readW0q h r (p.term coord)=p.read (fun i=>readW0q h r (coord i)) := by
  induction p with
  | atom i | lit i => rfl
  | add _ _ a b => exact congrArg₂ (·+·) a b
  | mul _ _ a b => exact congrArg₂ (·*·) a b
  | neg _ a => exact congrArg Neg.neg a
  | pow _ n a => exact congrArg (fun z=>z^n) a

set_option maxHeartbeats 2400000000
noncomputable def regR : Expr68 := (.add (.add (.add (.add (.add (.add (.mul (.lit 16) (.pow (.atom 1) 5)) (.mul (.neg (.lit 24)) (.mul (.pow (.atom 1) 2) (.pow (.atom 21) 3)))) (.add (.mul (.neg (.lit 16)) (.mul (.pow (.atom 0) 3) (.pow (.atom 1) 3))) (.mul (.lit 8) (.mul (.atom 18) (.pow (.atom 1) 3))))) (.add (.add (.mul (.lit 16) (.mul (.atom 1) (.pow (.atom 18) 2))) (.mul (.lit 16) (.mul (.atom 1) (.pow (.atom 22) 2)))) (.add (.mul (.lit 16) (.mul (.atom 23) (.pow (.atom 1) 2))) (.add (.mul (.lit 16) (.mul (.pow (.atom 1) 3) (.pow (.atom 16) 2))) (.mul (.lit 24) (.mul (.pow (.atom 1) 3) (.pow (.atom 21) 2))))))) (.add (.add (.add (.mul (.lit 48) (.mul (.atom 21) (.pow (.atom 1) 4))) (.mul (.lit 104) (.mul (.pow (.atom 1) 3) (.pow (.atom 17) 2)))) (.add (.mul (.mul (.neg (.lit 72)) (.atom 22)) (.mul (.atom 17) (.pow (.atom 1) 2))) (.add (.mul (.mul (.neg (.lit 56)) (.atom 1)) (.mul (.pow (.atom 16) 2) (.pow (.atom 17) 2))) (.mul (.mul (.neg (.lit 32)) (.atom 0)) (.mul (.atom 3) (.pow (.atom 1) 4)))))) (.add (.add (.mul (.mul (.neg (.lit 32)) (.atom 1)) (.mul (.atom 18) (.pow (.atom 17) 2))) (.mul (.mul (.neg (.lit 24)) (.atom 21)) (.mul (.pow (.atom 1) 2) (.pow (.atom 17) 2)))) (.add (.mul (.mul (.neg (.lit 16)) (.atom 1)) (.mul (.atom 19) (.atom 16))) (.add (.mul (.mul (.neg (.lit 16)) (.atom 21)) (.mul (.pow (.atom 0) 3) (.pow (.atom 1) 2))) (.mul (.mul (.neg (.lit 8)) (.atom 1)) (.mul (.atom 18) (.pow (.atom 16) 2)))))))) (.add (.add (.add (.add (.mul (.mul (.neg (.lit 8)) (.atom 1)) (.mul (.pow (.atom 21) 2) (.pow (.atom 16) 2))) (.mul (.mul (.neg (.lit 4)) (.atom 1)) (.mul (.pow (.atom 0) 3) (.pow (.atom 16) 2)))) (.add (.mul (.mul (.neg (.lit 4)) (.atom 2)) (.mul (.pow (.atom 0) 5) (.pow (.atom 1) 2))) (.add (.mul (.mul (.neg (.lit 2)) (.atom 4)) (.mul (.pow (.atom 0) 4) (.pow (.atom 1) 2))) (.mul (.mul (.lit 4) (.atom 1)) (.mul (.atom 18) (.pow (.atom 0) 3)))))) (.add (.add (.mul (.mul (.lit 8) (.atom 1)) (.mul (.atom 16) (.pow (.atom 17) 3))) (.mul (.mul (.lit 12) (.atom 5)) (.mul (.pow (.atom 0) 3) (.pow (.atom 1) 3)))) (.add (.mul (.mul (.lit 14) (.atom 3)) (.mul (.pow (.atom 0) 4) (.pow (.atom 1) 2))) (.add (.mul (.mul (.lit 16) (.atom 1)) (.mul (.atom 19) (.atom 17))) (.mul (.mul (.lit 16) (.atom 1)) (.mul (.atom 23) (.atom 21))))))) (.add (.add (.add (.mul (.mul (.lit 16) (.atom 22)) (.mul (.atom 16) (.pow (.atom 1) 2))) (.mul (.mul (.lit 16) (.atom 21)) (.mul (.pow (.atom 1) 2) (.pow (.atom 16) 2)))) (.add (.mul (.mul (.lit 16) (.pow (.atom 0) 2)) (.mul (.pow (.atom 1) 3) (.pow (.atom 3) 2))) (.add (.mul (.mul (.lit 16) (.pow (.atom 0) 4)) (.mul (.pow (.atom 1) 3) (.pow (.atom 2) 2))) (.mul (.mul (.lit 32) (.atom 16)) (.mul (.atom 17) (.pow (.atom 1) 3)))))) (.add (.add (.mul (.mul (.lit 40) (.atom 18)) (.mul (.atom 21) (.pow (.atom 1) 2))) (.mul (.mul (.lit 44) (.atom 2)) (.mul (.pow (.atom 0) 2) (.pow (.atom 1) 4)))) (.add (.mul (.mul (.lit 64) (.atom 1)) (.mul (.atom 17) (.pow (.atom 16) 3))) (.add (.mul (.mul (.atom 3) (.pow (.atom 0) 5)) (.mul (.pow (.atom 1) 2) (.pow (.atom 2) 2))) (.mul (.mul (.neg (.lit 43)) (.atom 2)) (.mul (.atom 3) (.mul (.pow (.atom 0) 3) (.pow (.atom 1) 3)))))))))) (.add (.add (.add (.add (.add (.mul (.mul (.neg (.lit 40)) (.atom 0)) (.mul (.atom 3) (.mul (.atom 21) (.pow (.atom 1) 3)))) (.mul (.mul (.neg (.lit 32)) (.atom 1)) (.mul (.atom 22) (.mul (.atom 21) (.atom 17))))) (.add (.mul (.mul (.neg (.lit 28)) (.atom 2)) (.mul (.pow (.atom 0) 2) (.mul (.pow (.atom 1) 2) (.pow (.atom 17) 2)))) (.add (.mul (.mul (.neg (.lit 20)) (.atom 0)) (.mul (.atom 18) (.mul (.atom 3) (.pow (.atom 1) 2)))) (.mul (.mul (.neg (.lit 16)) (.atom 0)) (.mul (.atom 3) (.mul (.pow (.atom 1) 2) (.pow (.atom 16) 2))))))) (.add (.add (.mul (.mul (.neg (.lit 12)) (.atom 6)) (.mul (.atom 17) (.mul (.pow (.atom 0) 2) (.pow (.atom 1) 2)))) (.mul (.mul (.neg (.lit 8)) (.atom 0)) (.mul (.atom 1) (.mul (.atom 23) (.atom 3))))) (.add (.mul (.mul (.neg (.lit 8)) (.atom 3)) (.mul (.atom 5) (.mul (.pow (.atom 0) 4) (.pow (.atom 1) 2)))) (.add (.mul (.mul (.neg (.lit 8)) (.atom 21)) (.mul (.pow (.atom 0) 2) (.mul (.pow (.atom 1) 2) (.pow (.atom 3) 2)))) (.mul (.mul (.neg (.lit 6)) (.atom 2)) (.mul (.atom 7) (.mul (.pow (.atom 0) 3) (.pow (.atom 1) 2)))))))) (.add (.add (.add (.mul (.mul (.neg (.lit 4)) (.atom 1)) (.mul (.atom 5) (.mul (.pow (.atom 0) 3) (.pow (.atom 16) 2)))) (.mul (.mul (.neg (.lit 4)) (.atom 1)) (.mul (.atom 7) (.mul (.pow (.atom 0) 5) (.pow (.atom 2) 2))))) (.add (.mul (.mul (.lit 2) (.atom 2)) (.mul (.atom 5) (.mul (.pow (.atom 0) 5) (.pow (.atom 1) 2)))) (.add (.mul (.mul (.lit 2) (.atom 2)) (.mul (.atom 7) (.mul (.pow (.atom 0) 3) (.pow (.atom 16) 2)))) (.mul (.mul (.lit 2) (.atom 2)) (.mul (.pow (.atom 0) 4) (.mul (.pow (.atom 1) 2) (.pow (.atom 3) 2))))))) (.add (.add (.mul (.mul (.lit 4) (.atom 0)) (.mul (.atom 3) (.mul (.pow (.atom 1) 2) (.pow (.atom 17) 2)))) (.mul (.mul (.lit 4) (.atom 2)) (.mul (.pow (.atom 0) 2) (.mul (.pow (.atom 1) 2) (.pow (.atom 21) 2))))) (.add (.mul (.mul (.lit 8) (.atom 1)) (.mul (.atom 16) (.mul (.atom 17) (.pow (.atom 21) 2)))) (.add (.mul (.mul (.lit 12) (.atom 1)) (.mul (.atom 16) (.mul (.atom 17) (.pow (.atom 0) 3)))) (.mul (.mul (.lit 16) (.atom 5)) (.mul (.atom 21) (.mul (.pow (.atom 0) 3) (.pow (.atom 1) 2))))))))) (.add (.add (.add (.add (.mul (.mul (.lit 28) (.atom 0)) (.mul (.atom 3) (.mul (.pow (.atom 1) 2) (.pow (.atom 21) 2)))) (.mul (.mul (.lit 28) (.atom 2)) (.mul (.pow (.atom 0) 2) (.mul (.pow (.atom 1) 2) (.pow (.atom 16) 2))))) (.add (.mul (.mul (.lit 32) (.atom 2)) (.mul (.atom 18) (.mul (.pow (.atom 0) 2) (.pow (.atom 1) 2)))) (.add (.mul (.mul (.lit 40) (.atom 1)) (.mul (.atom 22) (.mul (.atom 21) (.atom 16)))) (.mul (.mul (.lit 72) (.atom 1)) (.mul (.atom 18) (.mul (.atom 16) (.atom 17))))))) (.add (.add (.mul (.mul (.lit 80) (.atom 2)) (.mul (.atom 21) (.mul (.pow (.atom 0) 2) (.pow (.atom 1) 3)))) (.mul (.mul (.lit 128) (.atom 21)) (.mul (.atom 16) (.mul (.atom 17) (.pow (.atom 1) 2))))) (.add (.mul (.mul (.atom 1) (.atom 2)) (.mul (.atom 3) (.mul (.pow (.atom 0) 3) (.pow (.atom 16) 2)))) (.add (.mul (.mul (.neg (.lit 48)) (.mul (.atom 0) (.atom 3))) (.mul (.atom 16) (.mul (.atom 17) (.pow (.atom 1) 2)))) (.mul (.mul (.neg (.lit 20)) (.mul (.atom 0) (.atom 1))) (.mul (.atom 22) (.mul (.atom 3) (.atom 16)))))))) (.add (.add (.add (.mul (.mul (.neg (.lit 12)) (.mul (.atom 1) (.atom 6))) (.mul (.atom 21) (.mul (.atom 16) (.pow (.atom 0) 2)))) (.mul (.mul (.neg (.lit 8)) (.mul (.atom 1) (.atom 2))) (.mul (.atom 7) (.mul (.atom 21) (.pow (.atom 0) 3))))) (.add (.mul (.mul (.neg (.lit 8)) (.mul (.atom 2) (.atom 3))) (.mul (.atom 21) (.mul (.pow (.atom 0) 3) (.pow (.atom 1) 2)))) (.add (.mul (.mul (.neg (.lit 6)) (.mul (.atom 1) (.atom 2))) (.mul (.atom 6) (.mul (.atom 16) (.pow (.atom 0) 4)))) (.mul (.mul (.lit 4) (.mul (.atom 1) (.atom 2))) (.mul (.atom 3) (.mul (.atom 7) (.pow (.atom 0) 4))))))) (.add (.add (.mul (.mul (.lit 6) (.mul (.atom 1) (.atom 3))) (.mul (.atom 6) (.mul (.atom 16) (.pow (.atom 0) 3)))) (.mul (.mul (.lit 8) (.mul (.atom 0) (.atom 1))) (.mul (.atom 3) (.mul (.atom 21) (.pow (.atom 16) 2))))) (.add (.mul (.mul (.lit 16) (.mul (.atom 0) (.atom 1))) (.mul (.atom 22) (.mul (.atom 3) (.atom 17)))) (.add (.mul (.mul (.lit 32) (.mul (.atom 2) (.atom 16))) (.mul (.atom 17) (.mul (.pow (.atom 0) 2) (.pow (.atom 1) 2)))) (.mul (.mul (.neg (.lit 8)) (.mul (.atom 0) (.atom 1))) (.mul (.mul (.atom 3) (.atom 21)) (.mul (.atom 16) (.atom 17)))))))))))

theorem testR : zeroCheck ((runCode (regR.term coord)).plus
    (((runCode (.pow (.atom 0) 6)).mul fullR).neg))=true := by decide +kernel

theorem fromR (r : Remaining) (rows : FieldRows h r) :
    regR.read (fun i=>readW0q h r (coord i))=0 := by
  have d0 := (runCode_spec h r (regR.term coord)).plus
    (((runCode_spec h r (.pow (.atom 0) 6)).mul (fullR_ok r rows)).neg)
  rw [mul_zero,neg_zero,add_zero,reg_read] at d0
  exact zero_spec d0 (basis_ne h r) testR

end CommonTO
end QSR.Integration.Ord.AxisField.Lower
