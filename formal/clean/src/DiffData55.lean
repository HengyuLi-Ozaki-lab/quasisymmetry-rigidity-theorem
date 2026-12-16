import Digit55
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.Pack
set_option maxHeartbeats 1500000
set_option maxRecDepth 9000
variable {F : Type} [Field F] {σ : ℕ → F}

namespace Raw


noncomputable def clean : Raw → Bool :=
  @Raw.rec (fun _ => Bool) true (fun i _ _ q =>
    (digit i 34 == 0) && (digit i 35 == 0) && q)

noncomputable def part (j : ℕ) : Raw → Raw :=
  @Raw.rec (fun _ => Raw) .nil (fun i c _ q =>
    if digit i j == 0 then q else .node (replace55 i j) (c*(digit i j:ℤ)) q)

noncomputable def collect (p : Raw) : List ℕ → Raw :=
  @List.rec ℕ (fun _ => Raw) .nil (fun i _ q => (p.part i).plus q)


end Raw

noncomputable def dCode := 65536^2 + (65536:ℕ)^17

noncomputable def Data.diff (a : Data) : Data :=
  let p := Raw.times unitCode 1 (a.p.collect active55)
  let corr := if a.d == 0 then Raw.nil else Raw.times dCode (-(a.d:ℤ)) a.p
  ⟨a.ok && decide (a.b+3 < 65536) && a.p.clean, a.b+3, a.d+1, a.s,p.plus corr⟩

end QSR.Integration.Ord.AxisField.Lower.Pack
