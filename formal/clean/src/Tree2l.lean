import FormsG2l
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 900000000
set_option maxRecDepth 200000
attribute [local instance] czW1f

inductive Tree2l where
  | lit (n : ℕ)
  | leaf (x : Form65)
  | add (x y : Tree2l)
  | mul (x y : Tree2l)
  | neg (x : Tree2l)
  | pow (x : Tree2l) (n : ℕ)

noncomputable def Tree2l.raw : Tree2l → Form65 :=
  @Tree2l.rec (fun _ => Form65) (fun n => .lit (n:ℤ)) id
    (fun _ _ x y => .add x y) (fun _ _ x y => .mul x y) (fun _ x => negHW1j x)
    (fun _ n x => powHW1j x n)

noncomputable def Tree2l.eval (σ : ℕ → K) : Tree2l → K :=
  @Tree2l.rec (fun _ => K) (fun n => (n:K)) (Form65.eval σ)
    (fun _ _ x y => x+y) (fun _ _ x y => x*y) (fun _ x => -x)
    (fun _ n x => x^n)

theorem Tree2l.sound (σ : ℕ → K) (x : Tree2l) : x.raw.eval σ=x.eval σ := by
  induction x with
  | lit n => change ((n:ℤ):K)=(n:K);rw [Int.cast_natCast]
  | leaf => rfl
  | add x y h k => exact congrArg₂ (·+·) h k
  | mul x y h k => exact congrArg₂ (·*·) h k
  | neg x h => exact (negHW1j_eval σ x.raw).trans (congrArg Neg.neg h)
  | pow x n h => exact (powHW1j_eval σ x.raw n).trans (congrArg (·^n) h)

end QSR.Integration.Ord.AxisField.Lower
