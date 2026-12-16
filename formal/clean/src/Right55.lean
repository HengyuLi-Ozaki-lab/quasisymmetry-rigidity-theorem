import RightCode55
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 3000000
set_option maxRecDepth 12000
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable (h : Ready u m) (r : Remaining)

/-! The canonical Nat.cast for zero and one may differ definitionally
from the corresponding literals. Resolve this once, by induction. -/
noncomputable def rightRead55 : Term55 → K :=
  @Term55.rec (fun _ => K)
    (symbol55 h r) (fun n => if n=0 then 0 else if n=1 then 1 else (n:K))
    (fun _ _ x y => x+y) (fun _ _ x y => x*y) (fun _ x => -x) (fun _ x => x⁻¹)
    (fun _ x => δ x) (fun _ _ x y => x-y) (fun _ _ x y => x/y) (fun _ n x => x^n)

theorem rightRead55_eq (t : Term55) :
    rightRead55 h r t = read55 h r t := by
  induction t with
  | atom => rfl
  | lit n =>
    change (if n=0 then 0 else if n=1 then 1 else (n:K)) = (n:K)
    split_ifs with e d
    · rw [e,Nat.cast_zero]
    · rw [d,Nat.cast_one]
    · rfl
  | add x y a b => exact congrArg₂ (· + ·) a b
  | mul x y a b => exact congrArg₂ (· * ·) a b
  | neg x a => exact congrArg (fun z => -z) a
  | inv x a => exact congrArg (fun z => z⁻¹) a
  | der x a => exact congrArg δ a
  | sub x y a b => exact congrArg₂ (· - ·) a b
  | div x y a b => exact congrArg₂ (· / ·) a b
  | pow x n a => exact congrArg (fun z => z^n) a

set_option maxHeartbeats 30000000 in
theorem right55_eq : velocityPolynomial h r = read55 h r right55 := by
  rw [← rightRead55_eq]
  rfl

end QSR.Integration.Ord.AxisField.Lower
