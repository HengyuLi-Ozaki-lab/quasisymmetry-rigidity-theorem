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

noncomputable def subH : Term55 := (.add (.add (.sub (.mul (.mul (.lit 24) (.atom 53)) (.pow (.atom 41) 3)) (.mul (.mul (.lit 22) (.atom 54)) (.pow (.atom 41) 2))) (.mul (.mul (.lit 4) (.atom 55)) (.atom 41))) (.mul (.mul (.lit 56) (.atom 52)) (.pow (.atom 41) 4)))

theorem subH_read (h : Ready u m) (r : Remaining) :
    readW0q h r subH = (((((24*(δ^[1] (torque h)))*((W h)^3))-((22*(δ^[2] (torque h)))*((W h)^2)))+((4*(δ^[3] (torque h)))*(W h)))+((56*(δ^[0] (torque h)))*((W h)^4))) := by
  have z : readW0q h r subH = (((((((24:ℕ):K)*(δ^[1] (torque h)))*((W h)^3))-((((22:ℕ):K)*(δ^[2] (torque h)))*((W h)^2)))+((((4:ℕ):K)*(δ^[3] (torque h)))*(W h)))+((((56:ℕ):K)*(δ^[0] (torque h)))*((W h)^4))) := rfl
  simpa only [Nat.cast_ofNat] using z

theorem subH_test : ShearGc.test (1,1) (0,0) 5 4
    ((runCode subH).plus (shiftedH 3).neg)=true := by decide +kernel

theorem subH_face (r : Remaining) (rows : FieldRows h r)
    (g : Frame O s t (1,1) (0,0) (symbolW0q h r)) :
    Reduces O (s^5*t^4*readW0q h r subH) 0 :=
  read_head r g (correctShift r rows 3) 5 4 subH subH_test

end QSR.Integration.Ord.AxisField.Lower.ShearGc
