import Ops55
import Inv55
import DiffData55
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.Pack
set_option maxHeartbeats 1500000
set_option maxRecDepth 9000
variable {F : Type} [Field F] {σ : ℕ → F}


noncomputable def runCode : Term55 → Data :=
  @Term55.rec (fun _ => Data) Data.atom Data.lit (fun _ _ a b => a.plus b)
    (fun _ _ a b => a.mul b) (fun _ a => a.neg) (fun _ a => a.inverse)
    (fun _ a => a.diff) (fun _ _ a b => a.plus b.neg)
    (fun _ _ a b => a.mul b.inverse) (fun _ n a => a.power n)

noncomputable def empty : Raw → Bool :=
  @Raw.rec (fun _ => Bool) true (fun _ _ _ _ => false)

noncomputable def zeroCheck (x : Data) := x.ok && empty x.p

end QSR.Integration.Ord.AxisField.Lower.Pack
