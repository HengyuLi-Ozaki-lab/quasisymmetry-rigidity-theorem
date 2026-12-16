import Static0ag
import SourceH0ad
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

noncomputable def predictedH : Term55 := (.div (.mul (.mul (.neg (.add (.pow (.atom 7) 2) (.pow (.atom 2) 2))) (.add (.add (.sub (.pow (.atom 6) 2) (.mul (.mul (.lit 2) (.atom 6)) (.atom 7))) (.pow (.atom 7) 2)) (.pow (.atom 2) 2))) (.add (.add (.sub (.sub (.sub (.mul (.mul (.lit 54) (.pow (.atom 6) 2)) (.pow (.atom 7) 2)) (.mul (.mul (.lit 514) (.pow (.atom 6) 2)) (.pow (.atom 2) 2))) (.mul (.mul (.lit 54) (.atom 6)) (.pow (.atom 7) 3))) (.mul (.mul (.mul (.lit 114) (.atom 6)) (.atom 7)) (.pow (.atom 2) 2))) (.mul (.mul (.lit 5) (.pow (.atom 7) 2)) (.pow (.atom 2) 2))) (.mul (.lit 5) (.pow (.atom 2) 4)))) (.atom 2))

theorem allowsH : ordTest (runCode rawH)=true := by decide +kernel
theorem agreesH : zeroCheck ((runCode predictedH).plus (ordEval (runCode rawH)).neg)=true :=
  by decide +kernel

theorem valueH (r : Remaining) (rows : FieldRows h r) :
    Correct (symbolW0q h r) 0 (runCode rawH) := by
  have c := (runCode_spec h r mulH).mul (correctShift r rows 2)
  have z := zero_spec ((runCode_spec h r rawH).plus c.neg) (basis_ne h r) testH
  simp only [mul_zero,neg_zero,add_zero] at z
  rw [← z]
  exact runCode_spec h r rawH

theorem atH (r : Remaining) (rows : FieldRows h r) {a f y : ResidueField O}
    (g : Normal O (k h) (symbolW0q h r) a f y) :
    ((((-((y^2)+(a^2)))*((((f^2)-((2*f)*y))+(y^2))+(a^2)))*(((((((54*(f^2))*(y^2))-((514*(f^2))*(a^2)))-((54*f)*(y^3)))-(((114*f)*y)*(a^2)))+((5*(y^2))*(a^2)))+(5*(a^4))))/a)=0 := by
  have z := normal g (valueH r rows) allowsH predictedH agreesH
  change ((((-((y^2)+(a^2)))*((((f^2)-((((2:ℕ):ResidueField O)*f)*y))+(y^2))+(a^2)))*(((((((((54:ℕ):ResidueField O)*(f^2))*(y^2))-((((514:ℕ):ResidueField O)*(f^2))*(a^2)))-((((54:ℕ):ResidueField O)*f)*(y^3)))-(((((114:ℕ):ResidueField O)*f)*y)*(a^2)))+((((5:ℕ):ResidueField O)*(y^2))*(a^2)))+(((5:ℕ):ResidueField O)*(a^4))))/a)=0 at z
  simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one] using z

end QSR.Integration.Ord.AxisField.Lower.Cone0ag
