import FinalW4g
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 1600000000
set_option maxRecDepth 230000

namespace Face4h
open Drift4d

noncomputable def e : Form65 := .mul (.atom 13) (.mul (.atom 1) (.atom 1))
noncomputable def b : Form65 := .mul (.add (.lit 1) e) (.add (.lit 1) e)
noncomputable def back (j : ℕ) : Form65 :=
  if j=1 then .lit 1 else if j=12 then xi else if j=13 then e else if j=14 then zc else if j=15 then pc else .atom j
noncomputable def useForm (k : ℕ → Form65) : Form65 → Form65 :=
  @Form65.rec (fun _ => Form65) Form65.lit k
    (fun _ _ x y => .add x y) (fun _ _ x y => .mul x y)
noncomputable def chart (σ : ℕ → K) (j : ℕ) := (back j).eval σ
noncomputable def four (q₁ q₂ q₃ q₄ : Form65) : Form65 :=
  .add (.mul (.atom 9) q₁) (.add (.mul (.atom 12) q₂)
    (.add (.mul (.atom 14) q₃) (.mul (.atom 15) q₄)))
noncomputable def cube (q : Form65) (f : Form65) (extra : Form65) : Form65 :=
  sub (sub (.mul b q) (useForm back f)) extra
noncomputable def check3 (q f err : Form65) : Form65 := sub (sub q f) err

theorem used (k : ℕ → Form65) (σ : ℕ → K) (f : Form65) :
    (useForm k f).eval σ = f.eval (fun j => (k j).eval σ) := by
  induction f with
  | lit _ => rfl
  | atom _ => rfl
  | add x y hx hy => exact congrArg₂ (·+·) hx hy
  | mul x y hx hy => exact congrArg₂ (·*·) hx hy

end Face4h
end QSR.Integration.Ord.AxisField.Lower

