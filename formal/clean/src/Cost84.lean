import Radial83
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 6500000
set_option maxRecDepth 12000

noncomputable def tag84 (i : ℕ) : ℕ :=
  if (17 ≤ i && i ≤ 28) || (34 ≤ i && i ≤ 35) then 1 else 0
noncomputable def band84 (l i : ℕ) : ℕ := if l ≤ speed77 i then 1 else 0
noncomputable def tiny84 (l j i : ℕ) : Bool :=
  (i == 23) || ((j == l+1) && (speed77 i == l))
noncomputable def marked84 (l j m : ℕ) :=
  (List.range 36).any fun i => tiny84 l j i && Nat.ble 1 (digit m i)
noncomputable def safe84 (l m : ℕ) :=
  (List.range 36).all fun i => Nat.ble (speed77 i) (l+1) || Nat.ble (digit m i) 0
noncomputable def cost84 (l j D n m : ℕ) : Bool :=
  let a := cost63 wt77 m 36
  let b := cost63 tag84 m 36
  let c := cost63 speed77 m 36
  let z := cost63 (band84 l) m 36
  Nat.ble c j && Nat.ble (a+2*c) (n+2*j) && Nat.ble (b+c) (2+j) && Nat.ble z D &&
    safe84 l m && (Nat.ble (a+2*c+1) (n+2*j) || Nat.ble (b+c+1) (2+j) ||
      Nat.ble (z+1) D || marked84 l j m)

noncomputable def inside84 (l j D n : ℕ) : Raw → Bool :=
  @Raw.rec (fun _ => Bool) true (fun m _ _ r => cost84 l j D n m && r)
noncomputable def check84 (l j D : ℕ) (p : Pack.Data) : Bool :=
  p.ok && inside84 l j D (4+p.d) p.p

noncomputable def principal84 (j : ℕ) (hor : Bool) : Term55 :=
  let val := if hor then xSlot81 j else (z77 j).neg
  .mul (.pow (.atom 0) 4) (.mul (.lit 2) (.mul (xSlot81 0) val))
noncomputable def principalG84 : Term55 :=
  .mul (.pow (.atom 0) 4) (.mul (.lit 2) (.add (.pow (xSlot81 2) 2) (.pow (z77 2) 2)))

end QSR.Integration.Ord.AxisField.Lower
