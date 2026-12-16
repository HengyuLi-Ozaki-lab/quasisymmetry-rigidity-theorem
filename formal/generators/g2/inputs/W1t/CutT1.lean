import EvalT1
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 1600000000
set_option maxRecDepth 250000
attribute [local instance] czW1f
namespace PackT

noncomputable def price (i : ℕ) : ℕ :=
  if i=0 then 1 else if 17 ≤ i ∧ i ≤ 22 then i-15 else if 23 ≤ i ∧ i ≤ 28 then i-22 else
  if i=34 then 8 else if i=35 then 7 else if 42 ≤ i ∧ i < 52 then i-41 else i-54

noncomputable def tally (n : ℕ) : ℕ → ℕ :=
  @Nat.rec (fun _ => ℕ) 0 (fun j t => t + price j * digit n j)

noncomputable def score (n : ℕ) := tally n 62

noncomputable def Raw.height : Raw → ℕ :=
  @Raw.rec (fun _ => ℕ) 0 (fun i _ _ z => max (score i) z)

noncomputable def Raw.high (n : ℕ) : Raw → Raw :=
  @Raw.rec (fun _ => Raw) .nil (fun i u _ z => if n < score i then .node i u z else z)

noncomputable def block (m q : Data) : Data :=
  let n := m.p.height
  let t := 8+(m.d+q.d)
  let u : Data := ⟨q.ok && decide (n ≤ t), q.b,q.d,q.s, q.p.high (t-n)⟩
  m.mul u

inductive Plan where
  | leaf (i : ℕ) (m : Term55)
  | join (a b : Plan)

noncomputable def compute (q : ℕ → Term55) : Plan → Data :=
  @Plan.rec (fun _ => Data)
   (fun i m => block (runCode m) (runCode (q i))) (fun _ _ x y => x.plus y)

noncomputable def inspectPlan (q : ℕ → Term55) (p : Plan) (z : Term55) : Bool :=
  zeroCheck ((compute q p).plus (runCode z).neg)

end PackT

end QSR.Integration.Ord.AxisField.Lower
