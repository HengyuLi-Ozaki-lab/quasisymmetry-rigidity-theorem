import Raw70
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 6500000
set_option maxRecDepth 12000

noncomputable def mark77 (i : ℕ) : Bool := (17 ≤ i && i ≤ 22) || i == 34
noncomputable def wt77 (i : ℕ) : ℕ := if mark77 i then 3 else wt68 i
noncomputable def speed77 (i : ℕ) : ℕ := if mark77 i then speed70 i - 1 else speed70 i

noncomputable def factor77 (m : ℕ) : Bool :=
  (List.range 36).any (fun i => mark77 i && Nat.ble 1 (digit m i))
noncomputable def cost77 (n j m : ℕ) : Bool :=
  let a := cost63 wt77 m 36
  let b := cost63 speed77 m 36
  Nat.ble b j && Nat.ble (a+2*b) (n+2*j) &&
    (Nat.ble (a+2*b+1) (n+2*j) || factor77 m)
noncomputable def inside77 (n j : ℕ) : Raw → Bool :=
  @Raw.rec (fun _ => Bool) true (fun m _ _ r => cost77 n j m && r)
noncomputable def check77 (n j : ℕ) (p : Pack.Data) : Bool :=
  p.ok && inside77 (n+p.d) j p.p

end QSR.Integration.Ord.AxisField.Lower
