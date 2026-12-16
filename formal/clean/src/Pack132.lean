import Assembly131
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 68000000
set_option maxRecDepth 64000


noncomputable def raw132 (j : ℕ) : Term55 :=
  if 2 ≤ j ∧ j ≤ 8 then .atom j else
  if j=9 then .pow (.inv (.atom 0)) 2 else
  if j=11 then W74 else
  if 18 ≤ j ∧ j ≤ 25 then
    let p := vec97 ((j-18)/2)
    if j%2=0 then p.1 else p.2
  else if 26 ≤ j ∧ j ≤ 33 then .atom (j-17) else .lit 0

noncomputable def pack132 : Form65 → Pack.Data :=
  @Form65.rec (fun _ => Pack.Data) zlit65 (fun j => runCode (raw132 j))
    (fun _ _ x y => x.plus y) (fun _ _ x y => x.mul y)

variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable (h : Ready u m) (r : Remaining)

noncomputable def actual132 (j : ℕ) : K := read55 h r (raw132 j)
theorem pack_spec132 (p : Form65) :
    Correct (symbol55 h r) (p.eval (actual132 h r)) (pack132 p) := by
  induction p with
  | lit z => exact zlit65_spec _ _
  | atom j => exact runCode_spec h r (raw132 j)
  | add _ _ hp hq => exact hp.plus hq
  | mul _ _ hp hq => exact hp.mul hq

noncomputable def compare132 (p : Form65) (z : Term55) : Bool :=
  zeroCheck ((pack132 p).plus (runCode z).neg)

theorem matching132 (p : Form65) (z : Term55) (check : compare132 p z = true) :
    p.eval (actual132 h r) = read55 h r z := by
  letI : CharZero K := charZero_of_injective_algebraMap (algebraMap ℂ K).injective
  exact sub_eq_zero.mp (by
    rw [sub_eq_add_neg]
    exact zero_spec ((pack_spec132 h r p).plus (runCode_spec h r z).neg)
      (basis_ne h r) check)

end QSR.Integration.Ord.AxisField.Lower

