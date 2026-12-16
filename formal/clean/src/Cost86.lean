import Bits85
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 6500000
set_option maxRecDepth 12000

noncomputable def exp86 (i : ℕ) := if i=23 then 0 else tag84 i

noncomputable def weight86 (n j d m : ℕ) : Bool :=
  let a := dot85 wt77 m
  let b := dot85 exp86 m
  let c := dot85 speed77 m
  let z := dot85 (band84 2) m
  let u := j-c
  let lhs := 2*n+2*u+d
  Nat.ble c j && Nat.ble a lhs && Nat.ble b (n+u) && Nat.ble 1 (u+z) &&
    (Nat.ble (a+1) lhs || Nat.ble (b+1) (n+u) || (Nat.ble 1 u && Nat.ble 2 (u+z)))

noncomputable def inside86 (n j d : ℕ) : Raw → Bool :=
  @Raw.rec (fun _ => Bool) true (fun m _ _ r => weight86 n j d m && r)

noncomputable def check86 (n j : ℕ) (p : Pack.Data) : Bool :=
  p.ok && Nat.ble (36*6*p.b+1) 65536 && inside86 n j p.d p.p

noncomputable def factor86 (n : ℕ) : Term55 :=
  if n=5 then .mul (.lit 6) (.pow (.atom 2) 2) else .atom 2

noncomputable def rem86 (n : ℕ) (row top : Term55) : Term55 :=
  .sub (.mul (factor86 n) row) (.mul (.pow (.atom 0) (2*n)) top)

end QSR.Integration.Ord.AxisField.Lower
