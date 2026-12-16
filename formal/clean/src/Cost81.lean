import Assembly80
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 6500000
set_option maxRecDepth 12000

noncomputable def cost81 (n j m : ℕ) : Bool :=
  let a := cost63 wt77 m 36
  let c := cost63 speed77 m 36
  Nat.ble c j && Nat.ble (a+2*c) (n+2*j) &&
    (Nat.ble (c+1) j || Nat.ble (a+2*c+1) (n+2*j))

noncomputable def inside81 (n j : ℕ) : Raw → Bool :=
  @Raw.rec (fun _ => Bool) true (fun m _ _ r => cost81 n j m && r)

noncomputable def check81 (n j : ℕ) (p : Pack.Data) : Bool :=
  p.ok && inside81 (n+p.d) j p.p

end QSR.Integration.Ord.AxisField.Lower
