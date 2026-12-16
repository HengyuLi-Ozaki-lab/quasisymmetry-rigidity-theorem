import Static0ag
import SourceR0ad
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

noncomputable def predictedR : Term55 := (.div (.mul (.mul (.add (.pow (.atom 7) 2) (.pow (.atom 2) 2)) (.add (.add (.sub (.pow (.atom 6) 2) (.mul (.mul (.lit 2) (.atom 6)) (.atom 7))) (.pow (.atom 7) 2)) (.pow (.atom 2) 2))) (.add (.add (.sub (.mul (.lit 16) (.pow (.atom 6) 2)) (.mul (.mul (.lit 12) (.atom 6)) (.atom 7))) (.pow (.atom 7) 2)) (.pow (.atom 2) 2))) (.atom 2))

theorem allowsR : ordTest (runCode rawR)=true := by decide +kernel
theorem agreesR : zeroCheck ((runCode predictedR).plus (ordEval (runCode rawR)).neg)=true :=
  by decide +kernel

theorem valueR (r : Remaining) (rows : FieldRows h r) :
    Correct (symbolW0q h r) 0 (runCode rawR) := by
  have c := (runCode_spec h r mulR).mul (cached r rows 4)
  have z := zero_spec ((runCode_spec h r rawR).plus c.neg) (basis_ne h r) testR
  simp only [mul_zero,neg_zero,add_zero] at z
  rw [← z]
  exact runCode_spec h r rawR

theorem atR (r : Remaining) (rows : FieldRows h r) {a f y : ResidueField O}
    (g : Normal O (k h) (symbolW0q h r) a f y) :
    (((((y^2)+(a^2))*((((f^2)-((2*f)*y))+(y^2))+(a^2)))*((((16*(f^2))-((12*f)*y))+(y^2))+(a^2)))/a)=0 := by
  have z := normal g (valueR r rows) allowsR predictedR agreesR
  change (((((y^2)+(a^2))*((((f^2)-((((2:ℕ):ResidueField O)*f)*y))+(y^2))+(a^2)))*((((((16:ℕ):ResidueField O)*(f^2))-((((12:ℕ):ResidueField O)*f)*y))+(y^2))+(a^2)))/a)=0 at z
  simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one] using z

end QSR.Integration.Ord.AxisField.Lower.Cone0ag
