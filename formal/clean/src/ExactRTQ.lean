import ClockTQ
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
namespace CommonTQ
open FaceZ





open Time0s Time0t EndW0r CommonTB CommonTL Normal0as
open Scale0at (deriv)
variable {χ t : ℂ} {r : Remaining}
variable {s z : K} {j : ℕ} {d A B₀ C V₀ : ResidueField O}

set_option maxHeartbeats 2200000000
set_option maxRecDepth 400000

noncomputable def tailR : Expr68 := (.add (.add (.add (.add (.mul (.atom 0) (.add (.mul (.mul (.neg (.lit 12)) (.atom 7)) (.mul (.atom 18) (.mul (.pow (.atom 1) 3) (.pow (.atom 2) 2)))) (.add (.mul (.mul (.neg (.lit 8)) (.atom 24)) (.mul (.pow (.atom 1) 3) (.mul (.pow (.atom 2) 2) (.pow (.atom 4) 2)))) (.mul (.mul (.lit 80) (.atom 3)) (.mul (.atom 24) (.mul (.pow (.atom 1) 3) (.pow (.atom 2) 3))))))) (.mul (.pow (.atom 0) 2) (.add (.add (.add (.mul (.neg (.lit 16)) (.mul (.pow (.atom 1) 3) (.pow (.atom 2) 3))) (.mul (.mul (.lit 8) (.atom 19)) (.mul (.pow (.atom 1) 2) (.pow (.atom 2) 3)))) (.add (.mul (.mul (.lit 12) (.atom 6)) (.mul (.pow (.atom 1) 3) (.pow (.atom 2) 3))) (.mul (.mul (.lit 16) (.pow (.atom 1) 2)) (.mul (.pow (.atom 2) 3) (.pow (.atom 17) 2))))) (.add (.add (.mul (.mul (.lit 24) (.pow (.atom 1) 2)) (.mul (.pow (.atom 2) 3) (.pow (.atom 24) 2))) (.mul (.mul (.lit 104) (.pow (.atom 1) 2)) (.mul (.pow (.atom 2) 3) (.pow (.atom 18) 2)))) (.add (.mul (.mul (.neg (.lit 43)) (.atom 3)) (.mul (.atom 4) (.mul (.pow (.atom 1) 3) (.pow (.atom 2) 3)))) (.add (.mul (.mul (.neg (.lit 6)) (.atom 3)) (.mul (.atom 8) (.mul (.pow (.atom 1) 3) (.pow (.atom 2) 2)))) (.mul (.mul (.lit 32) (.atom 17)) (.mul (.atom 18) (.mul (.pow (.atom 1) 2) (.pow (.atom 2) 3)))))))))) (.add (.mul (.pow (.atom 0) 4) (.add (.mul (.mul (.lit 16) (.pow (.atom 1) 2)) (.mul (.pow (.atom 2) 3) (.pow (.atom 4) 2))) (.mul (.mul (.lit 44) (.atom 3)) (.mul (.pow (.atom 1) 2) (.pow (.atom 2) 4))))) (.mul (.lit 16) (.mul (.pow (.atom 2) 5) (.pow (.atom 0) 8))))) (.add (.add (.mul (.mul (.neg (.lit 2)) (.atom 5)) (.mul (.pow (.atom 1) 4) (.pow (.atom 2) 2))) (.mul (.mul (.lit 14) (.atom 4)) (.mul (.pow (.atom 1) 4) (.pow (.atom 2) 2)))) (.add (.mul (.mul (.lit 16) (.pow (.atom 1) 4)) (.mul (.pow (.atom 2) 3) (.pow (.atom 3) 2))) (.add (.mul (.mul (.neg (.lit 32)) (.atom 1)) (.mul (.atom 4) (.mul (.pow (.atom 2) 4) (.pow (.atom 0) 6)))) (.mul (.mul (.neg (.lit 20)) (.atom 19)) (.mul (.atom 4) (.mul (.pow (.atom 1) 3) (.pow (.atom 2) 2)))))))) (.add (.add (.add (.mul (.mul (.neg (.lit 16)) (.atom 4)) (.mul (.pow (.atom 1) 3) (.mul (.pow (.atom 2) 2) (.pow (.atom 17) 2)))) (.mul (.mul (.neg (.lit 8)) (.atom 4)) (.mul (.atom 6) (.mul (.pow (.atom 1) 4) (.pow (.atom 2) 2))))) (.add (.mul (.mul (.lit 2) (.atom 3)) (.mul (.pow (.atom 1) 4) (.mul (.pow (.atom 2) 2) (.pow (.atom 4) 2)))) (.mul (.mul (.lit 4) (.atom 4)) (.mul (.pow (.atom 1) 3) (.mul (.pow (.atom 2) 2) (.pow (.atom 18) 2)))))) (.add (.add (.mul (.mul (.lit 28) (.atom 4)) (.mul (.pow (.atom 1) 3) (.mul (.pow (.atom 2) 2) (.pow (.atom 24) 2)))) (.mul (.mul (.lit 48) (.atom 1)) (.mul (.atom 24) (.mul (.pow (.atom 2) 4) (.pow (.atom 0) 5))))) (.add (.mul (.mul (.neg (.lit 48)) (.mul (.atom 4) (.atom 17))) (.mul (.atom 18) (.mul (.pow (.atom 1) 3) (.pow (.atom 2) 2)))) (.add (.mul (.mul (.neg (.lit 40)) (.mul (.atom 4) (.atom 24))) (.mul (.pow (.atom 1) 2) (.mul (.pow (.atom 2) 3) (.pow (.atom 0) 3)))) (.mul (.mul (.lit 4) (.mul (.atom 2) (.atom 3))) (.mul (.atom 4) (.mul (.atom 8) (.pow (.atom 1) 4)))))))))
noncomputable def exactR : Expr68 :=
  .add (.mul (.pow (.atom 1) 3) mainR) (.mul (.pow (.atom 0) 4) tailR)

theorem wtRx : CommonTK.weights ord exactR=⟨true,12,0⟩ := by rfl

theorem checkRx : zeroCheck ((runCode (exactR.term src)).plus
    (((runCode (.pow (.atom 0) 6)).mul fullR).neg))=true := by decide +kernel

theorem actualR (r : Remaining) (rows : FieldRows h r) (e : K) :
    exactR.read (inputs h r e)=0 := by
  have c := (runCode_spec h r (exactR.term src)).plus
    (((runCode_spec h r (.pow (.atom 0) 6)).mul (fullR_ok r rows)).neg)
  rw [mul_zero,neg_zero,add_zero] at c
  have g := zero_spec c (basis_ne h r) checkRx
  have d : exactR.read (inputs h r e) = e^12*readW0q h r (exactR.term src) := by
    have d := CommonTL.project h r e ord src exactR
    rw [wtRx] at d
    exact d rfl
  rw [d,g,mul_zero]

end CommonTQ
end QSR.Integration.Ord.AxisField.Lower
