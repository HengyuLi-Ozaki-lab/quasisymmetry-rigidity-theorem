import Dual65
import Square65
import Targets65
noncomputable section
namespace QSR.Integration.Ord.AxisField.Fast
open QSR.Target QSR.LocalJet Third IsLocalRing Lower Lower.Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 7000000
set_option maxRecDepth 9000

noncomputable def weight65 (m : ℕ) := cost63 (order63 6) m 36

noncomputable def fits65 (n : ℕ) : Raw → Bool :=
  @Raw.rec (fun _ => Bool) true (fun m _ _ q => Nat.ble (weight65 m) n && q)

noncomputable def product65 (m : ℕ) : ℕ → Dual65 :=
  @Nat.rec (fun _ => Dual65) (.integer 1) (fun i r =>
    if digit m i == 0 then r else r.mul ((Dual65.slot i).power (digit m i)))

noncomputable def part65 (n m : ℕ) : Dual65 :=
  let w := weight65 m
  if Nat.ble (w+2) n then .integer 0
  else (Dual65.epsilon.power (n-w)).mul (product65 m 36)

noncomputable def trace65 (n : ℕ) : Raw → Dual65 :=
  @Raw.rec (fun _ => Dual65) (.integer 0) (fun m z _ r =>
    if Nat.ble (weight65 m+2) n then r
    else ((Dual65.integer z).mul (part65 n m)).plus r)

noncomputable def factor65 (p : Pack.Data) : Pack.Data :=
  (Data.lit (8*p.s)).mul ((Data.atom 2).power p.d)

noncomputable def check65 (n : ℕ) (p : Pack.Data) (w f : Form65) : Bool :=
  let v := trace65 n p.p
  p.ok && fits65 n p.p && zero65 v.c &&
    zero65 ((w.code.mul v.d).plus ((factor65 p).mul f.code).neg)

noncomputable def diff65 (x : Term55) : ℕ → Term55 :=
  @Nat.rec (fun _ => Term55) x (fun _ z => .der z)
noncomputable def prow65 (i : ℕ) : Term55 :=
  .mul (.atom 2) (diff65 originalP59 i)
noncomputable def hrow65 (i : ℕ) : Term55 := diff65 originalH59 i
noncomputable def grow65 (i : ℕ) : Term55 :=
  .mul (.mul (.lit 3) (.pow (.atom 2) 2)) (diff65 originalG59 i)

end QSR.Integration.Ord.AxisField.Fast
