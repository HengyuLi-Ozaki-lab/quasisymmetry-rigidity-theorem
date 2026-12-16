import Data73
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 6500000
set_option maxRecDepth 12000

noncomputable def X74 : Term55 := .mul (.inv (.atom 0)) (.atom 17)
noncomputable def W74 : Term55 := .mul (.atom 2) (.atom 1)
noncomputable def T74 : Term55 := .add (.der s73) (.mul (.mul (.lit 2) X74) s73)
noncomputable def rp74 : Term55 :=
  let c := Term55.mul (.atom 2) (.atom 3)
  let s := s73
  let x := X74
  let w := W74
  let z := T74
  let b := Term55.sub (.add (.sub c.neg (.mul (.lit 3) s))
    (.mul (.lit 2) (.pow w 2))) (.mul (.mul (.lit 2) w) x)
  .add (.add (.mul (.neg (s.pow 2)) b)
    (.mul (.lit 4) (.sub (.mul s z.der) (.mul z s.der))))
    (.add (.sub (.mul (.mul (.mul (.lit 10) w) s) z) (.mul (.mul (.mul (.lit 8) x) s) z))
      (.mul (.lit 8) (.pow z 2)))

noncomputable def rh74 : Term55 :=
  let c := Term55.mul (.atom 2) (.atom 3)
  let b := Term55.add (.sub c (.mul (.lit 5) s73)) (.mul (.lit 5) (.pow W74 2))
  .add (.mul (.neg (.pow s73 3)) b) (.mul (.mul (.mul (.lit 13) W74) (.pow s73 2)) T74)

noncomputable def rb74 : Term55 :=
  let a := Term55.atom 2
  let z := Term55.mul (.inv (.atom 0)) (.atom 18)
  let b := Term55.add (.mul (.lit 6) (.pow X74 2)) (.mul (.lit 2) z)
  .mul (.mul (.lit 2) (.pow a 2)) (.sub (.sub (.mul b s73)
      (.mul (.mul (.lit 2) X74) (a.mul (.atom 24)))) (a.mul (.atom 25)))

noncomputable def HP74 : Term55 :=
  let a := Term55.atom 2
  let b := Term55.add (a.mul (.atom 4)) (.mul (.lit 2) (.atom 8))
  .add H73 (.mul (.mul (a.pow 3) b) originalP59)

noncomputable def diffP74 : Term55 :=
  .sub (.mul (.mul (.lit 2) (.pow (.atom 2) 3)) originalP59) (.mul (.pow (.atom 0) 4) rp74)
noncomputable def diffH74 : Term55 :=
  .sub HP74 (.add (.add (.mul (.pow (.atom 0) 6) rh74) (.mul (.pow (.atom 0) 4) rb74))
    (.mul (.pow (.atom 0) 2) partB73))

noncomputable def weight74 (ph : Bool) (d m : ℕ) : Bool :=
  let a := cost63 wt68 m 36
  let b := cost63 speed70 m 36
  Nat.ble b 4 && (if ph then Nat.ble a (d+2) && (Nat.ble b 2 || Nat.ble a d)
    else Nat.ble (a+b) (d+5))
noncomputable def inside74 (ph : Bool) (d : ℕ) : Raw → Bool :=
  @Raw.rec (fun _ => Bool) true (fun m _ _ r => weight74 ph d m && r)
noncomputable def check74 (ph : Bool) (p : Pack.Data) : Bool :=
  p.ok && inside74 ph p.d p.p

end QSR.Integration.Ord.AxisField.Lower
