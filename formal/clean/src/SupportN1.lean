import JointCases150
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 1600000000
set_option maxRecDepth 250000
attribute [local instance] czW1f
noncomputable def shearN1 (i : ℕ) : ℕ :=
  if i=1 ∨ (23 ≤ i ∧ i ≤ 28) ∨ i=35 then 1 else 0
noncomputable def countN1 (i : ℕ) : ℕ :=
  if (17 ≤ i ∧ i ≤ 22) ∨ (24 ≤ i ∧ i ≤ 28) ∨ i=34 ∨ i=35 then 1 else 0
noncomputable def goodN1 (N M b u : ℕ) : Bool :=
  let d:=cost63 speedW1k u 36
  let a:=cost63 wt68 u 36
  let q:=cost63 shearN1 u 36
  let h:=cost63 countN1 u 36
  let p:=M-d
  Nat.ble d M && Nat.ble a (N+4*p) && Nat.ble (b+q) (d+4*p) && Nat.ble 2 (h+2*p)
noncomputable def allN1 (N M b : ℕ) : Raw→Bool :=
  @Raw.rec (fun _ => Bool) true (fun m _ _ r => goodN1 N M b m && r)
noncomputable def checkN1 (N M b : ℕ) (s : Pack.Data) := s.ok && allN1 (N+s.d) M b s.p

end QSR.Integration.Ord.AxisField.Lower
