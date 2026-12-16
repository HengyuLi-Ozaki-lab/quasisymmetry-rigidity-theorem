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

noncomputable def price2o (i : ℕ) : ℕ :=
  if i=0 then 1 else if 17 ≤ i ∧ i ≤ 22 then 2*(i-16)+1 else if 23 ≤ i ∧ i ≤ 28 then 2*(i-22) else
  if i=34 then 15 else if i=35 then 14 else if 42 ≤ i ∧ i < 52 then 2*(i-41) else 2*(i-51)

noncomputable def tally2o (n : ℕ) : ℕ → ℕ :=
  @Nat.rec (fun _ => ℕ) 0 (fun j t => t + price2o j * digit n j)

noncomputable def score2o (n : ℕ) := tally2o n 62

noncomputable def Raw.height2o : Raw → ℕ :=
  @Raw.rec (fun _ => ℕ) 0 (fun i _ _ z => max (score2o i) z)

noncomputable def Raw.high2o (n : ℕ) : Raw → Raw :=
  @Raw.rec (fun _ => Raw) .nil (fun i u _ z => if n < score2o i then .node i u z else z)

noncomputable def block2o (m q : Data) : Data :=
  let n := m.p.height2o
  let t := 7+(m.d+q.d)
  let u : Data := ⟨q.ok && decide (n ≤ t), q.b,q.d,q.s, q.p.high2o (t-n)⟩
  m.mul u

inductive Plan2o where
  | leaf (i : ℕ) (m : Term55)
  | join (a b : Plan2o)

noncomputable def compute2o (q : ℕ → Term55) : Plan2o → Data :=
  @Plan2o.rec (fun _ => Data)
   (fun i m => block2o (runCode m) (runCode (q i))) (fun _ _ x y => x.plus y)

noncomputable def inspectPlan2o (q : ℕ → Term55) (p : Plan2o) (z : Term55) : Bool :=
  zeroCheck ((compute2o q p).plus (runCode z).neg)

end PackT

end QSR.Integration.Ord.AxisField.Lower
