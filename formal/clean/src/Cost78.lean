import Cost77
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 6500000
set_option maxRecDepth 12000

noncomputable def count78 (i : ℕ) : ℕ := if mark77 i then 1 else 0
noncomputable def cost78 (n l j m : ℕ) : Bool :=
  let a := cost63 wt68 m 36
  let b := cost63 count78 m 36
  let c := cost63 speed77 m 36
  Nat.ble c j && Nat.ble (b+c) (l+j) && Nat.ble (a+2*(b+c)) (n+2*(l+j)) &&
    (Nat.ble (c+1) j || Nat.ble (a+2*(b+c)+1) (n+2*(l+j)))
noncomputable def inside78 (n l j : ℕ) : Raw → Bool :=
  @Raw.rec (fun _ => Bool) true (fun m _ _ r => cost78 n l j m && r)
noncomputable def check78 (n l j : ℕ) (p : Pack.Data) : Bool :=
  p.ok && inside78 (n+p.d) l j p.p

end QSR.Integration.Ord.AxisField.Lower
