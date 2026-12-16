import Raw70
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 6500000
set_option maxRecDepth 12000

noncomputable def cost73 (n m : ℕ) : Bool :=
  let a := cost63 wt68 m 36
  let b := cost63 speed70 m 36
  Nat.ble (a+b) n && Nat.ble (a+2*b) (n+2) && Nat.ble b 4

noncomputable def inside73 (n : ℕ) : Raw → Bool :=
  @Raw.rec (fun _ => Bool) true (fun m _ _ r => cost73 n m && r)

noncomputable def check73 (p : Pack.Data) : Bool :=
  p.ok && inside73 (6+p.d) p.p

noncomputable def H73 : Term55 :=
  let k := Term55.atom 0
  let a := Term55.atom 2
  let w := a.mul (.atom 1)
  let b := ((a.mul (.atom 3)).add (w.pow 2))
  let c := Term55.add (.mul (.lit 11) b) (.mul (.lit 6) (a.mul (.atom 23)))
  .mul (.neg (.mul (.lit 4) (a.pow 3)))
    (.add originalH59 (.mul (.div (.mul (k.pow 2) c) (.lit 6)) originalP59))

noncomputable def s73 : Term55 :=
  let a := Term55.atom 2
  ((a.mul (.atom 3)).add ((a.mul (.atom 1)).pow 2)).add (a.mul (.atom 23))

noncomputable def partA73 : Term55 :=
  let a := Term55.atom 2
  let x := Term55.mul (.inv (.atom 0)) (.atom 17)
  .mul (.mul (.mul (.lit 13) (s73.pow 2)) (a.mul (.atom 1)))
    (.add (.mul (.mul (.lit 2) x) s73) (a.mul (.atom 24)))

noncomputable def partB73 : Term55 :=
  let a := Term55.atom 2
  let k := Term55.inv (.atom 0)
  let x := k.mul (.atom 17)
  let i := k.mul (.atom 18)
  let j := k.mul (.atom 19)
  let l := k.mul (.atom 20)
  let s := s73
  let p := a.mul (.atom 24)
  let q := a.mul (.atom 25)
  let r := a.mul (.atom 26)
  let b : Term55 := .sub (.mul (.mul (.lit 6) (x.pow 4)) s) (.mul (.mul (.lit 6) (x.pow 3)) p)
  let c : Term55 := .add (.mul (.mul (.mul (.lit 18) (x.pow 2)) i) s) (.mul (.mul (.lit 7) (x.pow 2)) q)
  let d : Term55 := .add (.mul (.mul (.mul (.lit 15) x) i) p) (.mul (.mul (.mul (.lit 2) x) j) s)
  let e : Term55 := .add (x.mul r) (.mul (.mul (.lit 3) (i.pow 2)) s)
  let f : Term55 := .sub (.add (j.mul p) (l.mul s)) (i.mul q)
  .mul (.mul (.lit 8) (a.pow 2)) (.add (.sub (.sub (.sub b c) d) e) f)

noncomputable def leading73 : Term55 :=
  .add (.mul (.pow (.atom 0) 6) partA73) (.mul (.pow (.atom 0) 2) partB73)

end QSR.Integration.Ord.AxisField.Lower
