import Raw70
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 6500000
set_option maxRecDepth 12000

noncomputable def cost72 (n j m : ℕ) : Bool :=
  let a := cost63 wt68 m 36
  let b := cost63 speed70 m 36
  Nat.ble a n && Nat.ble (a+2*b) (n+2*j) && Nat.ble (a+b+1) (n+j)

noncomputable def inside72 (n j : ℕ) : Raw → Bool :=
  @Raw.rec (fun _ => Bool) true (fun m _ _ r => cost72 n j m && r)

noncomputable def check72 (n j : ℕ) (p : Pack.Data) : Bool :=
  p.ok && inside72 (n+p.d) j p.p

end QSR.Integration.Ord.AxisField.Lower
