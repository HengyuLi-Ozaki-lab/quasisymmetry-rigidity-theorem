import ProjectGc
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.ShearGc
open QSR.Target QSR.LocalJet Third IsLocalRing Fast PackT FaceZ
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 280000000
set_option maxRecDepth 170000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K}
variable {e s t : K} {κ : ResidueField O}

noncomputable def waitR : Term55 := (.add (.sub (.mul (.mul (.neg (.lit 4)) (.atom 43)) (.pow (.atom 41) 2)) (.mul (.mul (.lit 8) (.atom 44)) (.atom 41))) (.mul (.mul (.lit 32) (.pow (.atom 41) 3)) (.atom 42)))

theorem waitR_read (h : Ready u m) (r : Remaining) :
    readW0q h r waitR = (((((-4)*(δ^[1] (X h)))*((W h)^2))-((8*(δ^[2] (X h)))*(W h)))+((32*((W h)^3))*(δ^[0] (X h)))) := by
  have z : readW0q h r waitR = (((((-((4:ℕ):K))*(δ^[1] (X h)))*((W h)^2))-((((8:ℕ):K)*(δ^[2] (X h)))*(W h)))+((((32:ℕ):K)*((W h)^3))*(δ^[0] (X h)))) := rfl
  simpa only [Nat.cast_ofNat] using z

theorem waitR_test : ShearGc.test (0,0) (-1,0) 3 2
    ((runCode waitR).plus baseR.neg)=true := by decide +kernel

theorem waitR_face (r : Remaining) (rows : FieldRows h r)
    (g : Frame O s t (0,0) (-1,0) (symbolW0q h r)) :
    Reduces O (s^3*t^2*readW0q h r waitR) 0 :=
  read_head r g (correctR r rows) 3 2 waitR waitR_test

end QSR.Integration.Ord.AxisField.Lower.ShearGc
