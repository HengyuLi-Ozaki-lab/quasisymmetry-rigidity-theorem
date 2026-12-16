import Assembly96
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 10500000
set_option maxRecDepth 16000

noncomputable def vec97 : ℕ → Term55 × Term55 :=
  @Nat.rec (fun _ => Term55 × Term55) r81 (fun _ v => (v.1.der,v.2.der))

noncomputable def pair97 (wed : Bool) (n m : ℕ) : Term55 :=
  if wed then wedge81 (vec97 n) (vec97 m) else dot81 (vec97 n) (vec97 m)

end QSR.Integration.Ord.AxisField.Lower
