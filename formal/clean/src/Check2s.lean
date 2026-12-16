import Tables2s
import Normalize2s

noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.PackT.Scale2s
set_option maxRecDepth 190000
set_option maxHeartbeats 760000000

noncomputable def shape (n : ℕ) : Bool :=
  decide (digit n 1 = 0 ∧ (n / 65536^17) % 65536^24 = 0 ∧
    (n / 65536^46) % 65536^6 = 0 ∧ n / 65536^56 = 0)

noncomputable def support : Raw → Bool :=
  @Raw.rec (fun _ => Bool) true (fun n _ _ rest => shape n && rest)

noncomputable def accepted (m : ℕ) (r : Data) : Bool :=
  (r.ok && allGood m r.d r.p) && support r.p

theorem acceptR : accepted 4 dU0 = true := by decide +kernel
theorem acceptD : accepted 5 dU1 = true := by decide +kernel
theorem acceptH : accepted 5 h2s = true := by decide +kernel
theorem acceptF : accepted 9 f2s = true := by decide +kernel

end QSR.Integration.Ord.AxisField.Lower.PackT.Scale2s
