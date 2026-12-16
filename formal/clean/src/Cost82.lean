import Assembly81
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 6500000
set_option maxRecDepth 12000

noncomputable def higher82 (i : ℕ) : ℕ :=
  if (19 ≤ i ∧ i ≤ 21) ∨ (25 ≤ i ∧ i ≤ 27) then 1 else 0

noncomputable def cost82 (n j m : ℕ) : Bool :=
  let a := cost63 wt77 m 36
  let c := cost63 speed77 m 36
  let z := cost63 higher82 m 36
  let d := z + (j-c)
  Nat.ble c j && Nat.ble (a+2*c) (n+2*j) &&
    (Nat.ble 2 d || (Nat.ble 1 d && Nat.ble (a+2*c+1) (n+2*j)))

noncomputable def inside82 (n j : ℕ) : Raw → Bool :=
  @Raw.rec (fun _ => Bool) true (fun m _ _ r => cost82 n j m && r)

noncomputable def check82 (n j : ℕ) (p : Pack.Data) : Bool :=
  p.ok && inside82 (n+p.d) j p.p

end QSR.Integration.Ord.AxisField.Lower
