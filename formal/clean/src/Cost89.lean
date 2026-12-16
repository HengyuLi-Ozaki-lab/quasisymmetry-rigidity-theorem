import Six88
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 6500000
set_option maxRecDepth 12000

noncomputable def weight89 (J d m : ℕ) : Bool :=
  let c := dot85 speed77 m
  let i := dot85 wt77 m + 2*c
  let h := dot85 exp86 m + c
  Nat.ble i (2*J+d) && Nat.ble h J &&
    (Nat.ble (i+1) (2*J+d) || Nat.ble (h+1) J)

noncomputable def inside89 (J d : ℕ) : Raw → Bool :=
  @Raw.rec (fun _ => Bool) true (fun m _ _ r => weight89 J d m && r)

noncomputable def check89 (J : ℕ) (p : Pack.Data) : Bool :=
  p.ok && Nat.ble (36*6*p.b+1) 65536 && inside89 J p.d p.p

noncomputable def hx89 (i : ℕ) : Term55 :=
  let x := if i=6 then x88 else xSlot81 i
  .mul (.pow (.atom 2) i) (.mul (.pow (.atom 0) 2) x)
noncomputable def vy89 (i : ℕ) : Term55 :=
  let y := if i=6 then y88 else z77 i
  .mul (.pow (.atom 2) i) (.mul (.pow (.atom 0) 2) y)

noncomputable def rem89 (j fac : ℕ) (row face : Term55) : Term55 :=
  .sub (.mul (.mul (.lit fac) (.pow (.atom 2) j)) row) face

end QSR.Integration.Ord.AxisField.Lower
