import ScaleTL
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
namespace CommonTL
open FaceZ





open CommonTK (Order weights)

noncomputable def src (i : ℕ) : Term55 :=
    if i=0 then (.lit 1) else
    if i=1 then (.pow (.atom 0) 2) else
    if i=2 then (.atom 2) else
    if i=3 then (.atom 3) else
    if i=4 then (.atom 4) else
    if i=5 then (.atom 5) else
    if i=6 then (.atom 6) else
    if i=7 then (.atom 7) else
    if i=8 then (.atom 8) else
    if i=9 then (.atom 9) else
    if i=10 then (.atom 10) else
    if i=11 then (.atom 11) else
    if i=12 then (.atom 12) else
    if i=13 then (.atom 13) else
    if i=14 then (.atom 14) else
    if i=15 then (.atom 15) else
    if i=16 then (.atom 16) else
    if i=17 then (.atom 41) else
    if i=18 then (.atom 42) else
    if i=19 then (.atom 43) else
    if i=20 then (.atom 44) else
    if i=21 then (.atom 45) else
    if i=22 then (.atom 46) else
    if i=23 then (.atom 47) else
    if i=24 then (.atom 52) else
    if i=25 then (.atom 53) else
    if i=26 then (.atom 54) else
    if i=27 then (.atom 55) else
    if i=28 then (.atom 56) else (.atom 57)

noncomputable def ord (i : ℕ) : Order :=
    if i=0 then ⟨true,1,0⟩ else
    if i=1 then ⟨true,2,0⟩ else
    if i=2 then ⟨true,0,0⟩ else
    if i=3 then ⟨true,0,0⟩ else
    if i=4 then ⟨true,0,0⟩ else
    if i=5 then ⟨true,0,0⟩ else
    if i=6 then ⟨true,0,0⟩ else
    if i=7 then ⟨true,0,0⟩ else
    if i=8 then ⟨true,0,0⟩ else
    if i=9 then ⟨true,0,0⟩ else
    if i=10 then ⟨true,0,0⟩ else
    if i=11 then ⟨true,0,0⟩ else
    if i=12 then ⟨true,0,0⟩ else
    if i=13 then ⟨true,0,0⟩ else
    if i=14 then ⟨true,0,0⟩ else
    if i=15 then ⟨true,0,0⟩ else
    if i=16 then ⟨true,0,0⟩ else
    if i=17 then ⟨true,1,0⟩ else
    if i=18 then ⟨true,1,0⟩ else
    if i=19 then ⟨true,2,0⟩ else
    if i=20 then ⟨true,3,0⟩ else
    if i=21 then ⟨true,4,0⟩ else
    if i=22 then ⟨true,5,0⟩ else
    if i=23 then ⟨true,6,0⟩ else
    if i=24 then ⟨true,1,0⟩ else
    if i=25 then ⟨true,2,0⟩ else
    if i=26 then ⟨true,3,0⟩ else
    if i=27 then ⟨true,4,0⟩ else
    if i=28 then ⟨true,5,0⟩ else ⟨true,6,0⟩

noncomputable def inputs (h : Ready u m) (r : Remaining) (E : K) := pt h r E ord src

noncomputable def mainR : Expr68 := (.add (.add (.add (.add (.mul (.atom 0) (.add (.add (.mul (.mul (.neg (.lit 8)) (.atom 1)) (.mul (.atom 2) (.mul (.atom 26) (.atom 4)))) (.add (.mul (.mul (.neg (.lit 20)) (.mul (.atom 1) (.atom 2))) (.mul (.atom 25) (.mul (.atom 4) (.atom 17)))) (.mul (.mul (.neg (.lit 6)) (.mul (.atom 2) (.atom 3))) (.mul (.atom 7) (.mul (.atom 17) (.pow (.atom 1) 2)))))) (.add (.mul (.mul (.lit 8) (.mul (.atom 1) (.atom 2))) (.mul (.atom 4) (.mul (.atom 24) (.pow (.atom 17) 2)))) (.add (.mul (.mul (.lit 16) (.mul (.atom 1) (.atom 2))) (.mul (.atom 25) (.mul (.atom 4) (.atom 18)))) (.mul (.mul (.neg (.lit 8)) (.mul (.atom 1) (.atom 2))) (.mul (.mul (.atom 4) (.atom 24)) (.mul (.atom 17) (.atom 18)))))))) (.add (.mul (.pow (.atom 0) 2) (.add (.add (.add (.mul (.mul (.neg (.lit 4)) (.atom 3)) (.mul (.pow (.atom 1) 2) (.pow (.atom 2) 2))) (.mul (.mul (.atom 4) (.pow (.atom 1) 2)) (.mul (.pow (.atom 2) 2) (.pow (.atom 3) 2)))) (.add (.mul (.mul (.neg (.lit 28)) (.atom 1)) (.mul (.atom 3) (.mul (.pow (.atom 2) 2) (.pow (.atom 18) 2)))) (.add (.mul (.mul (.neg (.lit 4)) (.atom 2)) (.mul (.atom 8) (.mul (.pow (.atom 1) 2) (.pow (.atom 3) 2)))) (.mul (.mul (.lit 2) (.atom 3)) (.mul (.atom 6) (.mul (.pow (.atom 1) 2) (.pow (.atom 2) 2))))))) (.add (.add (.mul (.mul (.lit 4) (.atom 1)) (.mul (.atom 3) (.mul (.pow (.atom 2) 2) (.pow (.atom 24) 2)))) (.mul (.mul (.lit 28) (.atom 1)) (.mul (.atom 3) (.mul (.pow (.atom 2) 2) (.pow (.atom 17) 2))))) (.add (.mul (.mul (.lit 32) (.atom 1)) (.mul (.atom 3) (.mul (.atom 19) (.pow (.atom 2) 2)))) (.add (.mul (.mul (.neg (.lit 12)) (.mul (.atom 1) (.atom 2))) (.mul (.atom 7) (.mul (.atom 24) (.atom 17)))) (.mul (.mul (.lit 32) (.mul (.atom 1) (.atom 3))) (.mul (.atom 17) (.mul (.atom 18) (.pow (.atom 2) 2))))))))) (.mul (.pow (.atom 0) 3) (.add (.add (.add (.mul (.neg (.lit 24)) (.mul (.pow (.atom 2) 2) (.pow (.atom 24) 3))) (.add (.mul (.lit 16) (.mul (.atom 26) (.pow (.atom 2) 2))) (.mul (.mul (.neg (.lit 72)) (.atom 25)) (.mul (.atom 18) (.pow (.atom 2) 2))))) (.add (.mul (.mul (.neg (.lit 24)) (.atom 24)) (.mul (.pow (.atom 2) 2) (.pow (.atom 18) 2))) (.add (.mul (.mul (.neg (.lit 16)) (.atom 1)) (.mul (.atom 24) (.pow (.atom 2) 2))) (.mul (.mul (.lit 16) (.atom 25)) (.mul (.atom 17) (.pow (.atom 2) 2)))))) (.add (.add (.mul (.mul (.lit 16) (.atom 24)) (.mul (.pow (.atom 2) 2) (.pow (.atom 17) 2))) (.add (.mul (.mul (.lit 40) (.atom 19)) (.mul (.atom 24) (.pow (.atom 2) 2))) (.mul (.mul (.lit 16) (.atom 1)) (.mul (.atom 6) (.mul (.atom 24) (.pow (.atom 2) 2)))))) (.add (.add (.mul (.mul (.lit 128) (.atom 24)) (.mul (.atom 17) (.mul (.atom 18) (.pow (.atom 2) 2)))) (.mul (.mul (.neg (.lit 8)) (.mul (.atom 1) (.atom 2))) (.mul (.atom 3) (.mul (.atom 8) (.atom 24))))) (.add (.mul (.mul (.neg (.lit 8)) (.mul (.atom 1) (.atom 3))) (.mul (.atom 4) (.mul (.atom 24) (.pow (.atom 2) 2)))) (.mul (.mul (.lit 6) (.mul (.atom 1) (.atom 2))) (.mul (.atom 4) (.mul (.atom 7) (.atom 17))))))))))) (.add (.mul (.mul (.neg (.lit 4)) (.atom 2)) (.mul (.pow (.atom 1) 2) (.pow (.atom 17) 2))) (.add (.mul (.mul (.lit 4) (.atom 2)) (.mul (.atom 19) (.pow (.atom 1) 2))) (.mul (.mul (.lit 16) (.atom 1)) (.mul (.atom 2) (.pow (.atom 19) 2)))))) (.add (.add (.mul (.mul (.lit 16) (.atom 1)) (.mul (.atom 2) (.pow (.atom 25) 2))) (.add (.mul (.mul (.neg (.lit 56)) (.atom 1)) (.mul (.atom 2) (.mul (.pow (.atom 17) 2) (.pow (.atom 18) 2)))) (.mul (.mul (.neg (.lit 32)) (.atom 1)) (.mul (.atom 2) (.mul (.atom 19) (.pow (.atom 18) 2)))))) (.add (.mul (.mul (.neg (.lit 16)) (.atom 1)) (.mul (.atom 2) (.mul (.atom 20) (.atom 17)))) (.add (.mul (.mul (.neg (.lit 8)) (.atom 1)) (.mul (.atom 2) (.mul (.atom 19) (.pow (.atom 17) 2)))) (.mul (.mul (.neg (.lit 8)) (.atom 1)) (.mul (.atom 2) (.mul (.pow (.atom 24) 2) (.pow (.atom 17) 2)))))))) (.add (.add (.add (.mul (.mul (.neg (.lit 4)) (.atom 2)) (.mul (.atom 6) (.mul (.pow (.atom 1) 2) (.pow (.atom 17) 2)))) (.add (.mul (.mul (.lit 2) (.atom 3)) (.mul (.atom 8) (.mul (.pow (.atom 1) 2) (.pow (.atom 17) 2)))) (.mul (.mul (.lit 8) (.atom 1)) (.mul (.atom 2) (.mul (.atom 17) (.pow (.atom 18) 3)))))) (.add (.mul (.mul (.lit 12) (.atom 2)) (.mul (.atom 17) (.mul (.atom 18) (.pow (.atom 1) 2)))) (.add (.mul (.mul (.lit 16) (.atom 1)) (.mul (.atom 2) (.mul (.atom 20) (.atom 18)))) (.mul (.mul (.lit 16) (.atom 1)) (.mul (.atom 2) (.mul (.atom 26) (.atom 24))))))) (.add (.add (.mul (.mul (.lit 64) (.atom 1)) (.mul (.atom 2) (.mul (.atom 18) (.pow (.atom 17) 3)))) (.add (.mul (.mul (.atom 2) (.atom 3)) (.mul (.atom 4) (.mul (.pow (.atom 1) 2) (.pow (.atom 17) 2)))) (.mul (.mul (.neg (.lit 32)) (.mul (.atom 1) (.atom 2))) (.mul (.atom 25) (.mul (.atom 24) (.atom 18)))))) (.add (.mul (.mul (.lit 8) (.mul (.atom 1) (.atom 2))) (.mul (.atom 17) (.mul (.atom 18) (.pow (.atom 24) 2)))) (.add (.mul (.mul (.lit 40) (.mul (.atom 1) (.atom 2))) (.mul (.atom 25) (.mul (.atom 24) (.atom 17)))) (.mul (.mul (.lit 72) (.mul (.atom 1) (.atom 2))) (.mul (.atom 19) (.mul (.atom 17) (.atom 18)))))))))
noncomputable def fullR : PackT.Data := ((runCode (.mul (.mul (.lit 2) (.pow (.atom 2) 2)) (.pow (.atom 0) 2))).mul (Fast0w.raw 4))

theorem fullR_ok (r : Remaining) (rows : FieldRows h r) :
    Correct (symbolW0q h r) 0 fullR := by
  have q := (runCode_spec h r (.mul (.mul (.lit 2) (.pow (.atom 2) 2)) (.pow (.atom 0) 2))).mul (Fast0w.rawCorrect r rows 4)
  rw [mul_zero] at q
  exact q

theorem wtR : CommonTK.weights ord mainR=⟨true,6,0⟩ := by rfl

noncomputable def mainH : Expr68 := (.add (.add (.add (.add (.add (.mul (.atom 0) (.add (.add (.add (.add (.add (.mul (.mul (.neg (.lit 216)) (.atom 4)) (.mul (.pow (.atom 2) 2) (.pow (.atom 17) 4))) (.add (.mul (.mul (.neg (.lit 40)) (.atom 4)) (.mul (.pow (.atom 2) 2) (.pow (.atom 19) 2))) (.mul (.mul (.neg (.lit 24)) (.atom 4)) (.mul (.pow (.atom 2) 2) (.pow (.atom 25) 2))))) (.add (.mul (.mul (.neg (.lit 8)) (.atom 21)) (.mul (.atom 4) (.pow (.atom 2) 2))) (.add (.mul (.mul (.lit 16) (.atom 2)) (.mul (.atom 8) (.pow (.atom 19) 2))) (.mul (.mul (.lit 16) (.atom 2)) (.mul (.atom 8) (.pow (.atom 25) 2)))))) (.add (.add (.mul (.mul (.neg (.lit 1)) (.atom 5)) (.mul (.atom 1) (.mul (.pow (.atom 2) 2) (.pow (.atom 17) 2)))) (.add (.mul (.mul (.neg (.lit 1)) (.atom 1)) (.mul (.atom 2) (.mul (.pow (.atom 7) 2) (.pow (.atom 17) 2)))) (.mul (.mul (.neg (.lit 80)) (.atom 19)) (.mul (.atom 4) (.mul (.pow (.atom 2) 2) (.pow (.atom 17) 2)))))) (.add (.mul (.mul (.neg (.lit 56)) (.atom 2)) (.mul (.atom 8) (.mul (.pow (.atom 17) 2) (.pow (.atom 18) 2)))) (.add (.mul (.mul (.neg (.lit 40)) (.atom 20)) (.mul (.atom 4) (.mul (.atom 18) (.pow (.atom 2) 2)))) (.mul (.mul (.neg (.lit 32)) (.atom 1)) (.mul (.atom 2) (.mul (.atom 11) (.pow (.atom 17) 2)))))))) (.add (.add (.add (.mul (.mul (.neg (.lit 32)) (.atom 2)) (.mul (.atom 19) (.mul (.atom 8) (.pow (.atom 18) 2)))) (.add (.mul (.mul (.neg (.lit 20)) (.atom 1)) (.mul (.atom 2) (.mul (.atom 8) (.pow (.atom 17) 2)))) (.mul (.mul (.neg (.lit 16)) (.atom 1)) (.mul (.atom 4) (.mul (.pow (.atom 2) 2) (.pow (.atom 18) 2)))))) (.add (.mul (.mul (.neg (.lit 16)) (.atom 2)) (.mul (.atom 20) (.mul (.atom 8) (.atom 17)))) (.add (.mul (.mul (.neg (.lit 14)) (.atom 1)) (.mul (.atom 19) (.mul (.atom 4) (.pow (.atom 2) 2)))) (.mul (.mul (.neg (.lit 12)) (.atom 4)) (.mul (.atom 17) (.mul (.pow (.atom 2) 2) (.pow (.atom 18) 3))))))) (.add (.add (.mul (.mul (.neg (.lit 8)) (.atom 2)) (.mul (.atom 19) (.mul (.atom 8) (.pow (.atom 17) 2)))) (.add (.mul (.mul (.neg (.lit 8)) (.atom 2)) (.mul (.atom 8) (.mul (.pow (.atom 24) 2) (.pow (.atom 17) 2)))) (.mul (.mul (.neg (.lit 8)) (.atom 26)) (.mul (.atom 4) (.mul (.atom 24) (.pow (.atom 2) 2)))))) (.add (.mul (.mul (.neg (.lit 7)) (.atom 1)) (.mul (.atom 4) (.mul (.pow (.atom 2) 2) (.pow (.atom 17) 2)))) (.add (.mul (.mul (.lit 4) (.atom 1)) (.mul (.atom 2) (.mul (.atom 19) (.atom 8)))) (.mul (.mul (.lit 8) (.atom 1)) (.mul (.atom 2) (.mul (.atom 14) (.pow (.atom 17) 2))))))))) (.add (.add (.add (.add (.mul (.mul (.lit 8) (.atom 1)) (.mul (.atom 3) (.mul (.pow (.atom 8) 2) (.pow (.atom 17) 2)))) (.add (.mul (.mul (.lit 8) (.atom 2)) (.mul (.atom 8) (.mul (.atom 17) (.pow (.atom 18) 3)))) (.mul (.mul (.lit 16) (.atom 2)) (.mul (.atom 20) (.mul (.atom 8) (.atom 18)))))) (.add (.mul (.mul (.lit 16) (.atom 2)) (.mul (.atom 26) (.mul (.atom 8) (.atom 24)))) (.add (.mul (.mul (.lit 16) (.atom 4)) (.mul (.atom 18) (.mul (.pow (.atom 2) 2) (.pow (.atom 17) 3)))) (.mul (.mul (.lit 16) (.atom 4)) (.mul (.pow (.atom 2) 2) (.mul (.pow (.atom 24) 2) (.pow (.atom 17) 2))))))) (.add (.add (.mul (.mul (.lit 48) (.atom 19)) (.mul (.atom 4) (.mul (.pow (.atom 2) 2) (.pow (.atom 18) 2)))) (.add (.mul (.mul (.lit 60) (.atom 20)) (.mul (.atom 4) (.mul (.atom 17) (.pow (.atom 2) 2)))) (.mul (.mul (.lit 64) (.atom 2)) (.mul (.atom 8) (.mul (.atom 18) (.pow (.atom 17) 3)))))) (.add (.mul (.mul (.lit 64) (.atom 4)) (.mul (.pow (.atom 2) 2) (.mul (.pow (.atom 17) 2) (.pow (.atom 18) 2)))) (.add (.mul (.mul (.neg (.lit 68)) (.mul (.atom 19) (.atom 4))) (.mul (.atom 17) (.mul (.atom 18) (.pow (.atom 2) 2)))) (.mul (.mul (.neg (.lit 60)) (.mul (.atom 25) (.atom 4))) (.mul (.atom 24) (.mul (.atom 17) (.pow (.atom 2) 2)))))))) (.add (.add (.add (.mul (.mul (.neg (.lit 32)) (.mul (.atom 2) (.atom 25))) (.mul (.atom 8) (.mul (.atom 24) (.atom 18)))) (.add (.mul (.mul (.neg (.lit 12)) (.mul (.atom 1) (.atom 2))) (.mul (.atom 6) (.mul (.atom 8) (.pow (.atom 17) 2)))) (.mul (.mul (.neg (.lit 2)) (.mul (.atom 1) (.atom 3))) (.mul (.pow (.atom 2) 2) (.mul (.pow (.atom 4) 2) (.pow (.atom 17) 2)))))) (.add (.mul (.mul (.lit 4) (.mul (.atom 4) (.atom 17))) (.mul (.atom 18) (.mul (.pow (.atom 2) 2) (.pow (.atom 24) 2)))) (.add (.mul (.mul (.lit 8) (.mul (.atom 2) (.atom 8))) (.mul (.atom 17) (.mul (.atom 18) (.pow (.atom 24) 2)))) (.mul (.mul (.lit 10) (.mul (.atom 1) (.atom 4))) (.mul (.atom 6) (.mul (.pow (.atom 2) 2) (.pow (.atom 17) 2))))))) (.add (.add (.mul (.mul (.lit 10) (.mul (.atom 1) (.atom 4))) (.mul (.atom 17) (.mul (.atom 18) (.pow (.atom 2) 2)))) (.add (.mul (.mul (.lit 12) (.mul (.atom 1) (.atom 2))) (.mul (.atom 8) (.mul (.atom 17) (.atom 18)))) (.mul (.mul (.lit 16) (.mul (.atom 25) (.atom 4))) (.mul (.atom 24) (.mul (.atom 18) (.pow (.atom 2) 2)))))) (.add (.mul (.mul (.lit 40) (.mul (.atom 2) (.atom 25))) (.mul (.atom 8) (.mul (.atom 24) (.atom 17)))) (.add (.mul (.mul (.lit 72) (.mul (.atom 2) (.atom 19))) (.mul (.atom 8) (.mul (.atom 17) (.atom 18)))) (.mul (.mul (.neg (.lit 4)) (.mul (.atom 1) (.atom 2))) (.mul (.mul (.atom 3) (.atom 4)) (.mul (.atom 8) (.pow (.atom 17) 2))))))))))) (.mul (.pow (.atom 0) 2) (.add (.add (.add (.add (.add (.mul (.mul (.neg (.lit 72)) (.atom 7)) (.mul (.pow (.atom 2) 2) (.pow (.atom 17) 3))) (.mul (.mul (.neg (.lit 16)) (.atom 3)) (.mul (.atom 26) (.pow (.atom 2) 3)))) (.add (.mul (.mul (.neg (.lit 16)) (.atom 3)) (.mul (.pow (.atom 2) 3) (.pow (.atom 24) 3))) (.mul (.mul (.lit 12) (.atom 26)) (.mul (.pow (.atom 2) 2) (.pow (.atom 4) 2))))) (.add (.add (.mul (.mul (.neg (.lit 48)) (.atom 3)) (.mul (.atom 25) (.mul (.atom 18) (.pow (.atom 2) 3)))) (.mul (.mul (.neg (.lit 24)) (.atom 19)) (.mul (.atom 7) (.mul (.atom 18) (.pow (.atom 2) 2))))) (.add (.mul (.mul (.neg (.lit 24)) (.atom 25)) (.mul (.atom 7) (.mul (.atom 24) (.pow (.atom 2) 2)))) (.mul (.mul (.neg (.lit 24)) (.atom 25)) (.mul (.atom 18) (.mul (.pow (.atom 2) 2) (.pow (.atom 4) 2))))))) (.add (.add (.add (.mul (.mul (.neg (.lit 12)) (.atom 1)) (.mul (.atom 13) (.mul (.atom 17) (.pow (.atom 2) 2)))) (.mul (.mul (.neg (.lit 12)) (.atom 19)) (.mul (.atom 7) (.mul (.atom 17) (.pow (.atom 2) 2))))) (.add (.mul (.mul (.neg (.lit 12)) (.atom 24)) (.mul (.pow (.atom 2) 2) (.mul (.pow (.atom 4) 2) (.pow (.atom 17) 2)))) (.mul (.mul (.neg (.lit 8)) (.atom 2)) (.mul (.atom 26) (.mul (.atom 4) (.atom 8)))))) (.add (.add (.mul (.mul (.neg (.lit 6)) (.atom 1)) (.mul (.atom 7) (.mul (.atom 18) (.pow (.atom 2) 2)))) (.mul (.mul (.lit 8) (.atom 1)) (.mul (.atom 3) (.mul (.atom 24) (.pow (.atom 2) 3))))) (.add (.mul (.mul (.lit 16) (.atom 3)) (.mul (.atom 19) (.mul (.atom 24) (.pow (.atom 2) 3)))) (.mul (.mul (.lit 16) (.atom 3)) (.mul (.atom 25) (.mul (.atom 17) (.pow (.atom 2) 3)))))))) (.add (.add (.add (.add (.mul (.mul (.lit 24) (.atom 1)) (.mul (.atom 7) (.mul (.atom 17) (.pow (.atom 2) 2)))) (.mul (.mul (.lit 24) (.atom 7)) (.mul (.atom 17) (.mul (.pow (.atom 2) 2) (.pow (.atom 24) 2))))) (.add (.mul (.mul (.lit 30) (.atom 25)) (.mul (.atom 17) (.mul (.pow (.atom 2) 2) (.pow (.atom 4) 2)))) (.mul (.mul (.lit 36) (.atom 1)) (.mul (.atom 10) (.mul (.atom 17) (.pow (.atom 2) 2)))))) (.add (.add (.mul (.mul (.lit 36) (.atom 7)) (.mul (.atom 18) (.mul (.pow (.atom 2) 2) (.pow (.atom 17) 2)))) (.mul (.mul (.lit 48) (.atom 3)) (.mul (.atom 24) (.mul (.pow (.atom 2) 3) (.pow (.atom 18) 2))))) (.add (.mul (.mul (.lit 280) (.atom 3)) (.mul (.atom 24) (.mul (.pow (.atom 2) 3) (.pow (.atom 17) 2)))) (.mul (.mul (.neg (.lit 64)) (.mul (.atom 3) (.atom 24))) (.mul (.atom 17) (.mul (.atom 18) (.pow (.atom 2) 3))))))) (.add (.add (.add (.mul (.mul (.neg (.lit 20)) (.mul (.atom 2) (.atom 25))) (.mul (.atom 4) (.mul (.atom 8) (.atom 17)))) (.mul (.mul (.lit 6) (.mul (.atom 1) (.atom 6))) (.mul (.atom 7) (.mul (.atom 17) (.pow (.atom 2) 2))))) (.add (.mul (.mul (.lit 8) (.mul (.atom 2) (.atom 4))) (.mul (.atom 8) (.mul (.atom 24) (.pow (.atom 17) 2)))) (.mul (.mul (.lit 12) (.mul (.atom 1) (.atom 2))) (.mul (.atom 3) (.mul (.atom 15) (.atom 17)))))) (.add (.add (.mul (.mul (.lit 12) (.mul (.atom 24) (.atom 17))) (.mul (.atom 18) (.mul (.pow (.atom 2) 2) (.pow (.atom 4) 2)))) (.mul (.mul (.lit 16) (.mul (.atom 2) (.atom 25))) (.mul (.atom 4) (.mul (.atom 8) (.atom 18))))) (.add (.mul (.mul (.neg (.lit 18)) (.mul (.atom 1) (.atom 2))) (.mul (.mul (.atom 3) (.atom 7)) (.mul (.atom 8) (.atom 17)))) (.add (.mul (.mul (.neg (.lit 8)) (.mul (.atom 2) (.atom 4))) (.mul (.mul (.atom 8) (.atom 24)) (.mul (.atom 17) (.atom 18)))) (.mul (.mul (.lit 12) (.mul (.atom 1) (.atom 3))) (.mul (.mul (.atom 4) (.atom 7)) (.mul (.atom 17) (.pow (.atom 2) 2)))))))))))) (.add (.mul (.mul (.neg (.lit 88)) (.atom 26)) (.mul (.pow (.atom 2) 2) (.pow (.atom 17) 2))) (.mul (.mul (.neg (.lit 32)) (.atom 26)) (.mul (.pow (.atom 2) 2) (.pow (.atom 24) 2))))) (.add (.add (.mul (.mul (.neg (.lit 32)) (.atom 26)) (.mul (.pow (.atom 2) 2) (.pow (.atom 18) 2))) (.mul (.mul (.neg (.lit 32)) (.atom 24)) (.mul (.pow (.atom 2) 2) (.pow (.atom 25) 2)))) (.add (.mul (.mul (.neg (.lit 24)) (.pow (.atom 2) 2)) (.mul (.pow (.atom 24) 3) (.pow (.atom 17) 2))) (.add (.mul (.mul (.neg (.lit 16)) (.atom 19)) (.mul (.atom 26) (.pow (.atom 2) 2))) (.mul (.mul (.neg (.lit 16)) (.atom 27)) (.mul (.atom 18) (.pow (.atom 2) 2))))))) (.add (.add (.add (.mul (.mul (.neg (.lit 4)) (.atom 1)) (.mul (.atom 26) (.pow (.atom 2) 2))) (.mul (.mul (.lit 16) (.atom 20)) (.mul (.atom 25) (.pow (.atom 2) 2)))) (.add (.mul (.mul (.lit 16) (.atom 21)) (.mul (.atom 24) (.pow (.atom 2) 2))) (.mul (.mul (.lit 16) (.atom 27)) (.mul (.atom 17) (.pow (.atom 2) 2))))) (.add (.add (.mul (.mul (.lit 96) (.atom 25)) (.mul (.pow (.atom 2) 2) (.pow (.atom 17) 3))) (.mul (.mul (.lit 224) (.atom 24)) (.mul (.pow (.atom 2) 2) (.pow (.atom 17) 4)))) (.add (.mul (.mul (.neg (.lit 184)) (.atom 25)) (.mul (.atom 18) (.mul (.pow (.atom 2) 2) (.pow (.atom 17) 2)))) (.add (.mul (.mul (.neg (.lit 64)) (.atom 24)) (.mul (.atom 18) (.mul (.pow (.atom 2) 2) (.pow (.atom 17) 3)))) (.mul (.mul (.neg (.lit 40)) (.atom 20)) (.mul (.atom 24) (.mul (.atom 17) (.pow (.atom 2) 2))))))))) (.add (.add (.add (.add (.mul (.mul (.neg (.lit 32)) (.atom 19)) (.mul (.atom 25) (.mul (.atom 18) (.pow (.atom 2) 2)))) (.mul (.mul (.neg (.lit 16)) (.atom 24)) (.mul (.atom 17) (.mul (.pow (.atom 2) 2) (.pow (.atom 18) 3))))) (.add (.mul (.mul (.neg (.lit 16)) (.atom 17)) (.mul (.atom 18) (.mul (.pow (.atom 2) 2) (.pow (.atom 24) 3)))) (.mul (.mul (.neg (.lit 4)) (.atom 1)) (.mul (.atom 25) (.mul (.atom 17) (.pow (.atom 2) 2)))))) (.add (.add (.mul (.mul (.lit 8) (.atom 1)) (.mul (.atom 19) (.mul (.atom 24) (.pow (.atom 2) 2)))) (.mul (.mul (.lit 8) (.atom 1)) (.mul (.atom 25) (.mul (.atom 18) (.pow (.atom 2) 2))))) (.add (.mul (.mul (.lit 24) (.atom 1)) (.mul (.atom 24) (.mul (.pow (.atom 2) 2) (.pow (.atom 17) 2)))) (.add (.mul (.mul (.lit 24) (.atom 25)) (.mul (.atom 17) (.mul (.pow (.atom 2) 2) (.pow (.atom 24) 2)))) (.mul (.mul (.lit 32) (.atom 1)) (.mul (.atom 24) (.mul (.pow (.atom 2) 2) (.pow (.atom 18) 2)))))))) (.add (.add (.add (.mul (.mul (.lit 32) (.atom 19)) (.mul (.atom 25) (.mul (.atom 17) (.pow (.atom 2) 2)))) (.mul (.mul (.lit 56) (.atom 25)) (.mul (.atom 17) (.mul (.pow (.atom 2) 2) (.pow (.atom 18) 2))))) (.add (.mul (.mul (.lit 64) (.atom 19)) (.mul (.atom 24) (.mul (.pow (.atom 2) 2) (.pow (.atom 18) 2)))) (.mul (.mul (.lit 64) (.atom 25)) (.mul (.atom 18) (.mul (.pow (.atom 2) 2) (.pow (.atom 24) 2)))))) (.add (.add (.mul (.mul (.lit 72) (.atom 19)) (.mul (.atom 24) (.mul (.pow (.atom 2) 2) (.pow (.atom 17) 2)))) (.mul (.mul (.lit 72) (.atom 24)) (.mul (.pow (.atom 2) 2) (.mul (.pow (.atom 17) 2) (.pow (.atom 18) 2))))) (.add (.mul (.mul (.lit 104) (.atom 26)) (.mul (.atom 17) (.mul (.atom 18) (.pow (.atom 2) 2)))) (.add (.mul (.mul (.neg (.lit 96)) (.mul (.atom 19) (.atom 24))) (.mul (.atom 17) (.mul (.atom 18) (.pow (.atom 2) 2)))) (.mul (.mul (.neg (.lit 48)) (.mul (.atom 1) (.atom 24))) (.mul (.atom 17) (.mul (.atom 18) (.pow (.atom 2) 2))))))))))
noncomputable def fullH : PackT.Data := ((runCode (.mul (.lit 4) (.pow (.atom 2) 2))).mul (shiftedH 3))

theorem fullH_ok (r : Remaining) (rows : FieldRows h r) :
    Correct (symbolW0q h r) 0 fullH := by
  have q := (runCode_spec h r (.mul (.lit 4) (.pow (.atom 2) 2))).mul (correctShift r rows 3)
  rw [mul_zero] at q
  exact q

theorem wtH : CommonTK.weights ord mainH=⟨true,5,0⟩ := by rfl

set_option maxHeartbeats 2400000000
set_option maxRecDepth 500000

theorem lowR : CommonTA.test true 3 9 ((runCode (mainR.term src)).plus fullR.neg)=true := by
  decide +kernel

theorem Spot.rowR {E : K} (g : Spot h O E) (r : Remaining) (rows : FieldRows h r) :
    Reduces O (E^3*readW0q h r (mainR.term src)) 0 ∧
      mainR.read (inputs h r E)=E^6*readW0q h r (mainR.term src) :=
  g.read (a:=3) (n:=3) r wtR (fullR_ok r rows) lowR

theorem lowH : CommonTA.test true 3 9 ((runCode (mainH.term src)).plus fullH.neg)=true := by
  decide +kernel

theorem Spot.rowH {E : K} (g : Spot h O E) (r : Remaining) (rows : FieldRows h r) :
    Reduces O (E^3*readW0q h r (mainH.term src)) 0 ∧
      mainH.read (inputs h r E)=E^5*readW0q h r (mainH.term src) :=
  g.read (a:=2) (n:=3) r wtH (fullH_ok r rows) lowH

end CommonTL
end QSR.Integration.Ord.AxisField.Lower
