import Run55
noncomputable section
namespace QSR.Integration.Ord.AxisField.Fast
open QSR.Target QSR.LocalJet Third IsLocalRing Lower Lower.Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 3000000
set_option maxRecDepth 9000

/-! Weights of the available derivatives. Slots above the supplied order
are given a cost above the budget. -/
noncomputable def order56 (l i : ℕ) : ℕ :=
  if i < 17 then 0 else if i ≤ 22 then (if i-16 ≤ l then i-16 else 99)
  else if i ≤ 23 then 0 else if i ≤ 28 then (if i-22 ≤ l then i-22 else 99)
  else if i ≤ 33 then 0 else 99

noncomputable def level56 (l i : ℕ) : ℕ := order56 l i - 1
noncomputable def extra56 (l i : ℕ) : ℕ := level56 l i / 2

noncomputable def cost56 (w : ℕ → ℕ) (m : ℕ) : ℕ → ℕ :=
  Nat.rec 0 (fun i a => a + w i * digit m i)

noncomputable def fits56 (l n b t m : ℕ) : Bool :=
  Nat.ble (cost56 (order56 l) m 36) n &&
  Nat.ble (cost56 (level56 l) m 36) b &&
  Nat.ble (cost56 (extra56 l) m 36) t

noncomputable def inside56 (l n b t : ℕ) : Raw → Bool :=
  @Raw.rec (fun _ => Bool) true (fun i _ _ r => fits56 l n b t i && r)

noncomputable def small56 (l n b t : ℕ) (x : Pack.Data) : Bool := x.ok && inside56 l n b t x.p

noncomputable def hStar56 (P Y : Term55) : Term55 :=
  .add (.sub Y (.div (.mul (.pow (.atom 0) 2) (.der (.der P))) (.lit 6)))
    (.div (.mul (.mul (.mul (.atom 2) (.atom 1)) (.pow (.atom 0) 2)) (.der P)) (.lit 6))

noncomputable def angular56 : Term55 :=
  .sub (.mul (.mul (.mul (.lit 2) (.atom 0)) (.sub (.atom 17)
       (.mul (.mul (.atom 2) (.atom 0)) (.atom 1)))) (.atom 25))
    (.mul (.mul (.lit 2) (.sub (.mul (.atom 0) (.add (.add (.atom 23) (.atom 3))
       (.mul (.atom 2) (.pow (.atom 1) 2)))) (.div (.atom 2) (.pow (.atom 0) 3)))) (.atom 19))

noncomputable def head56 : Term55 :=
  .add (.add (.mul (.mul (.mul (.lit 12) (.pow (.atom 17) 3)) (.atom 24))
       (.inv (.atom 0)))
    (.mul (.mul (.mul (.lit 30) (.atom 17)) (.atom 24)) (.atom 18)))
    (.mul (.mul (.lit 12) (.pow (.atom 17) 2)) (.atom 25))


end QSR.Integration.Ord.AxisField.Fast
