import ModelStd
import CutGg
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.StationaryStrong
open QSR.Target QSR.LocalJet Third IsLocalRing Fast PackT
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 1100000000
set_option maxRecDepth 148000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {co : ConstantsIn O}

open Time0s Time0t EndW0r FaceZ Spectrum0x TraceGa
namespace Flat

noncomputable def regR : Expr68 := (.add (.add (.add (.add (.add (.add (.mul (.lit 16) (.pow (.atom 1) 5)) (.mul (.neg (.lit 24)) (.mul (.pow (.atom 1) 2) (.pow (.atom 12) 3)))) (.add (.mul (.neg (.lit 16)) (.mul (.pow (.atom 1) 3) (.pow (.atom 0) 3))) (.mul (.lit 8) (.mul (.atom 10) (.pow (.atom 1) 3))))) (.add (.add (.mul (.lit 16) (.mul (.atom 1) (.pow (.atom 10) 2))) (.mul (.lit 16) (.mul (.atom 1) (.pow (.atom 13) 2)))) (.add (.mul (.lit 16) (.mul (.atom 14) (.pow (.atom 1) 2))) (.add (.mul (.lit 16) (.mul (.pow (.atom 1) 3) (.pow (.atom 8) 2))) (.mul (.lit 24) (.mul (.pow (.atom 1) 3) (.pow (.atom 12) 2))))))) (.add (.add (.add (.mul (.lit 48) (.mul (.atom 12) (.pow (.atom 1) 4))) (.mul (.lit 104) (.mul (.pow (.atom 1) 3) (.pow (.atom 9) 2)))) (.add (.mul (.mul (.neg (.lit 72)) (.atom 13)) (.mul (.atom 9) (.pow (.atom 1) 2))) (.add (.mul (.mul (.neg (.lit 56)) (.atom 1)) (.mul (.pow (.atom 8) 2) (.pow (.atom 9) 2))) (.mul (.mul (.neg (.lit 32)) (.atom 1)) (.mul (.atom 10) (.pow (.atom 9) 2)))))) (.add (.add (.mul (.mul (.neg (.lit 32)) (.atom 3)) (.mul (.atom 0) (.pow (.atom 1) 4))) (.mul (.mul (.neg (.lit 24)) (.atom 12)) (.mul (.pow (.atom 1) 2) (.pow (.atom 9) 2)))) (.add (.mul (.mul (.neg (.lit 16)) (.atom 1)) (.mul (.atom 11) (.atom 8))) (.add (.mul (.mul (.neg (.lit 16)) (.atom 12)) (.mul (.pow (.atom 1) 2) (.pow (.atom 0) 3))) (.mul (.mul (.neg (.lit 8)) (.atom 1)) (.mul (.atom 10) (.pow (.atom 8) 2)))))))) (.add (.add (.add (.add (.mul (.mul (.neg (.lit 8)) (.atom 1)) (.mul (.pow (.atom 12) 2) (.pow (.atom 8) 2))) (.mul (.mul (.neg (.lit 4)) (.atom 1)) (.mul (.pow (.atom 0) 3) (.pow (.atom 8) 2)))) (.add (.mul (.mul (.neg (.lit 4)) (.atom 2)) (.mul (.pow (.atom 1) 2) (.pow (.atom 0) 5))) (.add (.mul (.mul (.neg (.lit 2)) (.atom 4)) (.mul (.pow (.atom 1) 2) (.pow (.atom 0) 4))) (.mul (.mul (.lit 4) (.atom 1)) (.mul (.atom 10) (.pow (.atom 0) 3)))))) (.add (.add (.mul (.mul (.lit 8) (.atom 1)) (.mul (.atom 8) (.pow (.atom 9) 3))) (.mul (.mul (.lit 12) (.atom 5)) (.mul (.pow (.atom 1) 3) (.pow (.atom 0) 3)))) (.add (.mul (.mul (.lit 14) (.atom 3)) (.mul (.pow (.atom 1) 2) (.pow (.atom 0) 4))) (.add (.mul (.mul (.lit 16) (.atom 1)) (.mul (.atom 11) (.atom 9))) (.mul (.mul (.lit 16) (.atom 1)) (.mul (.atom 14) (.atom 12))))))) (.add (.add (.add (.mul (.mul (.lit 16) (.atom 13)) (.mul (.atom 8) (.pow (.atom 1) 2))) (.mul (.mul (.lit 16) (.atom 12)) (.mul (.pow (.atom 1) 2) (.pow (.atom 8) 2)))) (.add (.mul (.mul (.lit 16) (.pow (.atom 1) 3)) (.mul (.pow (.atom 2) 2) (.pow (.atom 0) 4))) (.add (.mul (.mul (.lit 16) (.pow (.atom 1) 3)) (.mul (.pow (.atom 3) 2) (.pow (.atom 0) 2))) (.mul (.mul (.lit 32) (.atom 8)) (.mul (.atom 9) (.pow (.atom 1) 3)))))) (.add (.add (.mul (.mul (.lit 40) (.atom 10)) (.mul (.atom 12) (.pow (.atom 1) 2))) (.mul (.mul (.lit 44) (.atom 2)) (.mul (.pow (.atom 1) 4) (.pow (.atom 0) 2)))) (.add (.mul (.mul (.lit 64) (.atom 1)) (.mul (.atom 9) (.pow (.atom 8) 3))) (.add (.mul (.mul (.atom 3) (.pow (.atom 1) 2)) (.mul (.pow (.atom 2) 2) (.pow (.atom 0) 5))) (.mul (.mul (.neg (.lit 43)) (.atom 2)) (.mul (.atom 3) (.mul (.pow (.atom 1) 3) (.pow (.atom 0) 3)))))))))) (.add (.add (.add (.add (.add (.mul (.mul (.neg (.lit 40)) (.atom 3)) (.mul (.atom 12) (.mul (.atom 0) (.pow (.atom 1) 3)))) (.mul (.mul (.neg (.lit 32)) (.atom 1)) (.mul (.atom 13) (.mul (.atom 12) (.atom 9))))) (.add (.mul (.mul (.neg (.lit 28)) (.atom 2)) (.mul (.pow (.atom 1) 2) (.mul (.pow (.atom 0) 2) (.pow (.atom 9) 2)))) (.add (.mul (.mul (.neg (.lit 20)) (.atom 10)) (.mul (.atom 3) (.mul (.atom 0) (.pow (.atom 1) 2)))) (.mul (.mul (.neg (.lit 16)) (.atom 3)) (.mul (.atom 0) (.mul (.pow (.atom 1) 2) (.pow (.atom 8) 2))))))) (.add (.add (.mul (.mul (.neg (.lit 12)) (.atom 6)) (.mul (.atom 9) (.mul (.pow (.atom 1) 2) (.pow (.atom 0) 2)))) (.mul (.mul (.neg (.lit 8)) (.atom 1)) (.mul (.atom 14) (.mul (.atom 3) (.atom 0))))) (.add (.mul (.mul (.neg (.lit 8)) (.atom 3)) (.mul (.atom 5) (.mul (.pow (.atom 1) 2) (.pow (.atom 0) 4)))) (.add (.mul (.mul (.neg (.lit 8)) (.atom 12)) (.mul (.pow (.atom 1) 2) (.mul (.pow (.atom 3) 2) (.pow (.atom 0) 2)))) (.mul (.mul (.neg (.lit 6)) (.atom 2)) (.mul (.atom 7) (.mul (.pow (.atom 1) 2) (.pow (.atom 0) 3)))))))) (.add (.add (.add (.mul (.mul (.neg (.lit 4)) (.atom 1)) (.mul (.atom 5) (.mul (.pow (.atom 0) 3) (.pow (.atom 8) 2)))) (.mul (.mul (.neg (.lit 4)) (.atom 1)) (.mul (.atom 7) (.mul (.pow (.atom 2) 2) (.pow (.atom 0) 5))))) (.add (.mul (.mul (.lit 2) (.atom 2)) (.mul (.atom 5) (.mul (.pow (.atom 1) 2) (.pow (.atom 0) 5)))) (.add (.mul (.mul (.lit 2) (.atom 2)) (.mul (.atom 7) (.mul (.pow (.atom 0) 3) (.pow (.atom 8) 2)))) (.mul (.mul (.lit 2) (.atom 2)) (.mul (.pow (.atom 1) 2) (.mul (.pow (.atom 3) 2) (.pow (.atom 0) 4))))))) (.add (.add (.mul (.mul (.lit 4) (.atom 2)) (.mul (.pow (.atom 1) 2) (.mul (.pow (.atom 12) 2) (.pow (.atom 0) 2)))) (.mul (.mul (.lit 4) (.atom 3)) (.mul (.atom 0) (.mul (.pow (.atom 1) 2) (.pow (.atom 9) 2))))) (.add (.mul (.mul (.lit 8) (.atom 1)) (.mul (.atom 8) (.mul (.atom 9) (.pow (.atom 12) 2)))) (.add (.mul (.mul (.lit 12) (.atom 1)) (.mul (.atom 8) (.mul (.atom 9) (.pow (.atom 0) 3)))) (.mul (.mul (.lit 16) (.atom 5)) (.mul (.atom 12) (.mul (.pow (.atom 1) 2) (.pow (.atom 0) 3))))))))) (.add (.add (.add (.add (.mul (.mul (.lit 28) (.atom 2)) (.mul (.pow (.atom 1) 2) (.mul (.pow (.atom 0) 2) (.pow (.atom 8) 2)))) (.mul (.mul (.lit 28) (.atom 3)) (.mul (.atom 0) (.mul (.pow (.atom 1) 2) (.pow (.atom 12) 2))))) (.add (.mul (.mul (.lit 32) (.atom 2)) (.mul (.atom 10) (.mul (.pow (.atom 1) 2) (.pow (.atom 0) 2)))) (.add (.mul (.mul (.lit 40) (.atom 1)) (.mul (.atom 13) (.mul (.atom 12) (.atom 8)))) (.mul (.mul (.lit 72) (.atom 1)) (.mul (.atom 10) (.mul (.atom 8) (.atom 9))))))) (.add (.add (.mul (.mul (.lit 80) (.atom 2)) (.mul (.atom 12) (.mul (.pow (.atom 1) 3) (.pow (.atom 0) 2)))) (.mul (.mul (.lit 128) (.atom 12)) (.mul (.atom 8) (.mul (.atom 9) (.pow (.atom 1) 2))))) (.add (.mul (.mul (.atom 1) (.atom 2)) (.mul (.atom 3) (.mul (.pow (.atom 0) 3) (.pow (.atom 8) 2)))) (.add (.mul (.mul (.neg (.lit 48)) (.mul (.atom 3) (.atom 0))) (.mul (.atom 8) (.mul (.atom 9) (.pow (.atom 1) 2)))) (.mul (.mul (.neg (.lit 20)) (.mul (.atom 1) (.atom 13))) (.mul (.atom 3) (.mul (.atom 0) (.atom 8)))))))) (.add (.add (.add (.mul (.mul (.neg (.lit 12)) (.mul (.atom 1) (.atom 6))) (.mul (.atom 12) (.mul (.atom 8) (.pow (.atom 0) 2)))) (.mul (.mul (.neg (.lit 8)) (.mul (.atom 1) (.atom 2))) (.mul (.atom 7) (.mul (.atom 12) (.pow (.atom 0) 3))))) (.add (.mul (.mul (.neg (.lit 8)) (.mul (.atom 2) (.atom 3))) (.mul (.atom 12) (.mul (.pow (.atom 1) 2) (.pow (.atom 0) 3)))) (.add (.mul (.mul (.neg (.lit 6)) (.mul (.atom 1) (.atom 2))) (.mul (.atom 6) (.mul (.atom 8) (.pow (.atom 0) 4)))) (.mul (.mul (.lit 4) (.mul (.atom 1) (.atom 2))) (.mul (.atom 3) (.mul (.atom 7) (.pow (.atom 0) 4))))))) (.add (.add (.mul (.mul (.lit 6) (.mul (.atom 1) (.atom 3))) (.mul (.atom 6) (.mul (.atom 8) (.pow (.atom 0) 3)))) (.mul (.mul (.lit 8) (.mul (.atom 1) (.atom 3))) (.mul (.atom 12) (.mul (.atom 0) (.pow (.atom 8) 2))))) (.add (.mul (.mul (.lit 16) (.mul (.atom 1) (.atom 13))) (.mul (.atom 3) (.mul (.atom 0) (.atom 9)))) (.add (.mul (.mul (.lit 32) (.mul (.atom 2) (.atom 8))) (.mul (.atom 9) (.mul (.pow (.atom 1) 2) (.pow (.atom 0) 2)))) (.mul (.mul (.neg (.lit 8)) (.mul (.atom 1) (.atom 3))) (.mul (.mul (.atom 12) (.atom 0)) (.mul (.atom 8) (.atom 9)))))))))))

noncomputable def regCoord (i : ℕ) : Term55 :=
  if i=0 then (.pow (.atom 0) 2) else
  if i=1 then (.atom 2) else
  if i=2 then (.atom 3) else
  if i=3 then (.atom 4) else
  if i=4 then (.atom 5) else
  if i=5 then (.atom 6) else
  if i=6 then (.atom 7) else
  if i=7 then (.atom 8) else
  if i=8 then (.mul (.pow (.pow (.atom 0) 2) 1) (.atom 41)) else
  if i=9 then (.mul (.pow (.pow (.atom 0) 2) 1) (.atom 42)) else
  if i=10 then (.mul (.pow (.pow (.atom 0) 2) 2) (.atom 43)) else
  if i=11 then (.mul (.pow (.pow (.atom 0) 2) 3) (.atom 44)) else
  if i=12 then (.mul (.pow (.pow (.atom 0) 2) 1) (.atom 52)) else
  if i=13 then (.mul (.pow (.pow (.atom 0) 2) 2) (.atom 53)) else
  if i=14 then (.mul (.pow (.pow (.atom 0) 2) 3) (.atom 54)) else
  .lit 0

theorem regTest : zeroCheck ((runCode (regR.term regCoord)).plus
    (((runCode (.pow (.atom 0) 8)).mul lowerR).neg))=true := by decide +kernel

theorem reg_read (r : Remaining) (p : Expr68) :
    readW0q h r (p.term regCoord)=p.read (fun i=>readW0q h r (regCoord i)) := by
  induction p with
  | atom i | lit i => rfl
  | add _ _ a b => exact congrArg₂ (·+·) a b
  | mul _ _ a b => exact congrArg₂ (·*·) a b
  | neg _ a => exact congrArg Neg.neg a
  | pow _ n a => exact congrArg (fun z=>z^n) a

theorem fromR (r : Remaining) (rows : FieldRows h r) :
    regR.read (fun i=>readW0q h r (regCoord i))=0 := by
  have c := (runCode_spec h r (regR.term regCoord)).plus
    (((runCode_spec h r (.pow (.atom 0) 8)).mul (correctLower r rows)).neg)
  rw [mul_zero,neg_zero,add_zero,reg_read] at c
  exact zero_spec c (basis_ne h r) regTest

end Flat
end QSR.Integration.Ord.AxisField.Lower.StationaryStrong
