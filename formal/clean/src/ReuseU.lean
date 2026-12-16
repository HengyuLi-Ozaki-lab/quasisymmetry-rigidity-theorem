import StagedU
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.PackT
set_option maxHeartbeats 45000000
set_option maxRecDepth 200000

noncomputable def reuseU (d : ℕ → Data) : Plan → Data :=
  @Plan.rec (fun _ => Data)
    (fun i m => block (runCode m) (d i)) (fun _ _ a b => a.plus b)

theorem reuseU_correct (q : ℕ → Term55) (d : ℕ → Data)
    (hq : ∀ i, runCode (q i) = d i) (p : Plan) : compute q p = reuseU d p := by
  induction p with
  | leaf i m => exact congrArg (block (runCode m)) (hq i)
  | join _ _ h k => exact congrArg₂ Data.plus h k

noncomputable def inspectCachedU (d : ℕ → Data) (p : Plan) (z : Term55) :=
  zeroCheck ((reuseU d p).plus (runCode z).neg)

theorem transferU {q : ℕ → Term55} {d : ℕ → Data}
    (hq : ∀ i, runCode (q i) = d i) (p : Plan) (z : Term55) :
    inspectPlan q p z = inspectCachedU d p z :=
  congrArg (fun v : Data => zeroCheck (v.plus (runCode z).neg)) (reuseU_correct q d hq p)

end QSR.Integration.Ord.AxisField.Lower.PackT

