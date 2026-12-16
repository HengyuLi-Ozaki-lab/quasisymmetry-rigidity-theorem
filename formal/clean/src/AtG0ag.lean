import Static0ag
import SourceG00ae
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.Cone0ag
open QSR.Target QSR.LocalJet Third IsLocalRing Fast PackT FaceZ Triple0ac
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 500000000
set_option maxRecDepth 170000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K}
variable {e i s t : K} {ν : ℚ} {ι : ResidueField O}

noncomputable def predictedG : Term55 := (.div (.mul (.mul (.neg (.add (.pow (.atom 7) 2) (.pow (.atom 2) 2))) (.add (.add (.sub (.pow (.atom 6) 2) (.mul (.mul (.lit 2) (.atom 6)) (.atom 7))) (.pow (.atom 7) 2)) (.pow (.atom 2) 2))) (.add (.sub (.sub (.sub (.sub (.add (.add (.sub (.sub (.sub (.sub (.add (.add (.sub (.mul (.mul (.lit 3680) (.pow (.atom 6) 5)) (.atom 7)) (.mul (.mul (.lit 8838) (.pow (.atom 6) 4)) (.pow (.atom 7) 2))) (.mul (.mul (.lit 9418) (.pow (.atom 6) 4)) (.pow (.atom 2) 2))) (.mul (.mul (.lit 7428) (.pow (.atom 6) 3)) (.pow (.atom 7) 3))) (.mul (.mul (.mul (.lit 7732) (.pow (.atom 6) 3)) (.atom 7)) (.pow (.atom 2) 2))) (.mul (.mul (.lit 2535) (.pow (.atom 6) 2)) (.pow (.atom 7) 4))) (.mul (.mul (.mul (.lit 1020) (.pow (.atom 6) 2)) (.pow (.atom 7) 2)) (.pow (.atom 2) 2))) (.mul (.mul (.lit 397) (.pow (.atom 6) 2)) (.pow (.atom 2) 4))) (.mul (.mul (.lit 268) (.atom 6)) (.pow (.atom 7) 5))) (.mul (.mul (.mul (.lit 1390) (.atom 6)) (.pow (.atom 7) 3)) (.pow (.atom 2) 2))) (.mul (.mul (.mul (.lit 558) (.atom 6)) (.atom 7)) (.pow (.atom 2) 4))) (.mul (.lit 3) (.pow (.atom 7) 6))) (.mul (.mul (.lit 109) (.pow (.atom 7) 4)) (.pow (.atom 2) 2))) (.mul (.mul (.lit 69) (.pow (.atom 7) 2)) (.pow (.atom 2) 4))) (.mul (.lit 37) (.pow (.atom 2) 6)))) (.pow (.atom 2) 2))

theorem allowsG : ordTest (runCode srcG0)=true := by decide +kernel
theorem agreesG : zeroCheck ((runCode predictedG).plus (ordEval (runCode srcG0)).neg)=true :=
  by decide +kernel

theorem valueG (r : Remaining) (rows : FieldRows h r) :
    Correct (symbolW0q h r) 0 (runCode srcG0) := by
  have c := (runCode_spec h r facG0).mul (ShearGd.givenG0_correct r rows)
  have z := zero_spec ((runCode_spec h r srcG0).plus c.neg) (basis_ne h r) tstG0
  simp only [mul_zero,neg_zero,add_zero] at z
  rw [← z]
  exact runCode_spec h r srcG0

theorem atG (r : Remaining) (rows : FieldRows h r) {a f y : ResidueField O}
    (g : Normal O (k h) (symbolW0q h r) a f y) :
    ((((-((y^2)+(a^2)))*((((f^2)-((2*f)*y))+(y^2))+(a^2)))*((((((((((((((((3680*(f^5))*y)-((8838*(f^4))*(y^2)))+((9418*(f^4))*(a^2)))+((7428*(f^3))*(y^3)))-(((7732*(f^3))*y)*(a^2)))-((2535*(f^2))*(y^4)))-(((1020*(f^2))*(y^2))*(a^2)))-((397*(f^2))*(a^4)))+((268*f)*(y^5)))+(((1390*f)*(y^3))*(a^2)))-(((558*f)*y)*(a^4)))-(3*(y^6)))-((109*(y^4))*(a^2)))-((69*(y^2))*(a^4)))+(37*(a^6))))/(a^2))=0 := by
  have z := normal g (valueG r rows) allowsG predictedG agreesG
  change ((((-((y^2)+(a^2)))*((((f^2)-((((2:ℕ):ResidueField O)*f)*y))+(y^2))+(a^2)))*((((((((((((((((((3680:ℕ):ResidueField O)*(f^5))*y)-((((8838:ℕ):ResidueField O)*(f^4))*(y^2)))+((((9418:ℕ):ResidueField O)*(f^4))*(a^2)))+((((7428:ℕ):ResidueField O)*(f^3))*(y^3)))-(((((7732:ℕ):ResidueField O)*(f^3))*y)*(a^2)))-((((2535:ℕ):ResidueField O)*(f^2))*(y^4)))-(((((1020:ℕ):ResidueField O)*(f^2))*(y^2))*(a^2)))-((((397:ℕ):ResidueField O)*(f^2))*(a^4)))+((((268:ℕ):ResidueField O)*f)*(y^5)))+(((((1390:ℕ):ResidueField O)*f)*(y^3))*(a^2)))-(((((558:ℕ):ResidueField O)*f)*y)*(a^4)))-(((3:ℕ):ResidueField O)*(y^6)))-((((109:ℕ):ResidueField O)*(y^4))*(a^2)))-((((69:ℕ):ResidueField O)*(y^2))*(a^4)))+(((37:ℕ):ResidueField O)*(a^6))))/(a^2))=0 at z
  simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one] using z

end QSR.Integration.Ord.AxisField.Lower.Cone0ag
