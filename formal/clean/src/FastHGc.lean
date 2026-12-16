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

noncomputable def fastH : Term55 := (.sub (.sub (.sub (.add (.add (.mul (.mul (.neg (.lit 8)) (.pow (.atom 53) 2)) (.atom 52)) (.mul (.mul (.mul (.lit 6) (.atom 53)) (.pow (.atom 52) 2)) (.atom 41))) (.mul (.mul (.mul (.lit 16) (.atom 53)) (.pow (.atom 52) 2)) (.atom 42))) (.mul (.mul (.lit 8) (.atom 54)) (.pow (.atom 52) 2))) (.mul (.mul (.lit 6) (.pow (.atom 52) 3)) (.pow (.atom 41) 2))) (.mul (.mul (.mul (.lit 4) (.pow (.atom 52) 3)) (.atom 41)) (.atom 42)))

theorem fastH_read (h : Ready u m) (r : Remaining) :
    readW0q h r fastH = ((((((((-8)*((δ^[1] (torque h))^2))*(δ^[0] (torque h)))+(((6*(δ^[1] (torque h)))*((δ^[0] (torque h))^2))*(W h)))+(((16*(δ^[1] (torque h)))*((δ^[0] (torque h))^2))*(δ^[0] (X h))))-((8*(δ^[2] (torque h)))*((δ^[0] (torque h))^2)))-((6*((δ^[0] (torque h))^3))*((W h)^2)))-(((4*((δ^[0] (torque h))^3))*(W h))*(δ^[0] (X h)))) := by
  have z : readW0q h r fastH = ((((((((-((8:ℕ):K))*((δ^[1] (torque h))^2))*(δ^[0] (torque h)))+(((((6:ℕ):K)*(δ^[1] (torque h)))*((δ^[0] (torque h))^2))*(W h)))+(((((16:ℕ):K)*(δ^[1] (torque h)))*((δ^[0] (torque h))^2))*(δ^[0] (X h))))-((((8:ℕ):K)*(δ^[2] (torque h)))*((δ^[0] (torque h))^2)))-((((6:ℕ):K)*((δ^[0] (torque h))^3))*((W h)^2)))-(((((4:ℕ):K)*((δ^[0] (torque h))^3))*(W h))*(δ^[0] (X h)))) := rfl
  simpa only [Nat.cast_ofNat] using z

theorem fastH_test : ShearGc.test (1,1) (1,2) 5 8
    ((runCode fastH).plus (shiftedH 3).neg)=true := by decide +kernel

theorem fastH_face (r : Remaining) (rows : FieldRows h r)
    (g : Frame O s t (1,1) (1,2) (symbolW0q h r)) :
    Reduces O (s^5*t^8*readW0q h r fastH) 0 :=
  read_head r g (correctShift r rows 3) 5 8 fastH fastH_test

end QSR.Integration.Ord.AxisField.Lower.ShearGc
