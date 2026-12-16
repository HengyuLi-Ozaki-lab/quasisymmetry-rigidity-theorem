import FoldW0q
import NodesW0q
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 18000000
set_option maxRecDepth 16000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable (h : Ready u m) (r : Remaining)
namespace RewriteW0q

noncomputable def same : Term55 → Term55 → Bool :=
  @Term55.rec (fun _ => Term55 → Bool)
    (fun n  t => @Term55.rec (fun _ => Bool) (fun m => n == m) (fun _ => false) (fun _ _ _ _ => false) (fun _ _ _ _ => false) (fun _ _ => false) (fun _ _ => false) (fun _ _ => false) (fun _ _ _ _ => false) (fun _ _ _ _ => false) (fun _ _ _ => false) t)
    (fun n  t => @Term55.rec (fun _ => Bool) (fun _ => false) (fun m => n == m) (fun _ _ _ _ => false) (fun _ _ _ _ => false) (fun _ _ => false) (fun _ _ => false) (fun _ _ => false) (fun _ _ _ _ => false) (fun _ _ _ _ => false) (fun _ _ _ => false) t)
    (fun _ _ h0 h1 t => @Term55.rec (fun _ => Bool) (fun _ => false) (fun _ => false) (fun y0 y1 _ _ => h0 y0 && h1 y1) (fun _ _ _ _ => false) (fun _ _ => false) (fun _ _ => false) (fun _ _ => false) (fun _ _ _ _ => false) (fun _ _ _ _ => false) (fun _ _ _ => false) t)
    (fun _ _ h0 h1 t => @Term55.rec (fun _ => Bool) (fun _ => false) (fun _ => false) (fun _ _ _ _ => false) (fun y0 y1 _ _ => h0 y0 && h1 y1) (fun _ _ => false) (fun _ _ => false) (fun _ _ => false) (fun _ _ _ _ => false) (fun _ _ _ _ => false) (fun _ _ _ => false) t)
    (fun _ h0 t => @Term55.rec (fun _ => Bool) (fun _ => false) (fun _ => false) (fun _ _ _ _ => false) (fun _ _ _ _ => false) (fun y0 _ => h0 y0) (fun _ _ => false) (fun _ _ => false) (fun _ _ _ _ => false) (fun _ _ _ _ => false) (fun _ _ _ => false) t)
    (fun _ h0 t => @Term55.rec (fun _ => Bool) (fun _ => false) (fun _ => false) (fun _ _ _ _ => false) (fun _ _ _ _ => false) (fun _ _ => false) (fun y0 _ => h0 y0) (fun _ _ => false) (fun _ _ _ _ => false) (fun _ _ _ _ => false) (fun _ _ _ => false) t)
    (fun _ h0 t => @Term55.rec (fun _ => Bool) (fun _ => false) (fun _ => false) (fun _ _ _ _ => false) (fun _ _ _ _ => false) (fun _ _ => false) (fun _ _ => false) (fun y0 _ => h0 y0) (fun _ _ _ _ => false) (fun _ _ _ _ => false) (fun _ _ _ => false) t)
    (fun _ _ h0 h1 t => @Term55.rec (fun _ => Bool) (fun _ => false) (fun _ => false) (fun _ _ _ _ => false) (fun _ _ _ _ => false) (fun _ _ => false) (fun _ _ => false) (fun _ _ => false) (fun y0 y1 _ _ => h0 y0 && h1 y1) (fun _ _ _ _ => false) (fun _ _ _ => false) t)
    (fun _ _ h0 h1 t => @Term55.rec (fun _ => Bool) (fun _ => false) (fun _ => false) (fun _ _ _ _ => false) (fun _ _ _ _ => false) (fun _ _ => false) (fun _ _ => false) (fun _ _ => false) (fun _ _ _ _ => false) (fun y0 y1 _ _ => h0 y0 && h1 y1) (fun _ _ _ => false) t)
    (fun _ n h0 t => @Term55.rec (fun _ => Bool) (fun _ => false) (fun _ => false) (fun _ _ _ _ => false) (fun _ _ _ _ => false) (fun _ _ => false) (fun _ _ => false) (fun _ _ => false) (fun _ _ _ _ => false) (fun _ _ _ _ => false) (fun y0 m _ => h0 y0 && n == m) t)

theorem same_spec (x y : Term55) (ok : same x y = true) : x = y := by
  induction x generalizing y with
  | atom n  =>
    cases y with
    | atom m =>
      change (n == m) = true at ok
      exact congrArg Term55.atom (beq_iff_eq.mp ok)
    | _ => exact False.elim (Bool.false_ne_true ok)
  | lit n  =>
    cases y with
    | lit m =>
      change (n == m) = true at ok
      exact congrArg Term55.lit (beq_iff_eq.mp ok)
    | _ => exact False.elim (Bool.false_ne_true ok)
  | add x0 x1 h0 h1 =>
    cases y with
    | add y0 y1 =>
      change (same x0 y0 && same x1 y1) = true at ok
      have q := Bool.and_eq_true_iff.mp ok
      exact congrArg₂ Term55.add (h0 _ q.1) (h1 _ q.2)
    | _ => exact False.elim (Bool.false_ne_true ok)
  | mul x0 x1 h0 h1 =>
    cases y with
    | mul y0 y1 =>
      change (same x0 y0 && same x1 y1) = true at ok
      have q := Bool.and_eq_true_iff.mp ok
      exact congrArg₂ Term55.mul (h0 _ q.1) (h1 _ q.2)
    | _ => exact False.elim (Bool.false_ne_true ok)
  | neg x0 h0 =>
    cases y with
    | neg y0 =>
      change (same x0 y0) = true at ok
      exact congrArg Term55.neg (h0 _ ok)
    | _ => exact False.elim (Bool.false_ne_true ok)
  | inv x0 h0 =>
    cases y with
    | inv y0 =>
      change (same x0 y0) = true at ok
      exact congrArg Term55.inv (h0 _ ok)
    | _ => exact False.elim (Bool.false_ne_true ok)
  | der x0 h0 =>
    cases y with
    | der y0 =>
      change (same x0 y0) = true at ok
      exact congrArg Term55.der (h0 _ ok)
    | _ => exact False.elim (Bool.false_ne_true ok)
  | sub x0 x1 h0 h1 =>
    cases y with
    | sub y0 y1 =>
      change (same x0 y0 && same x1 y1) = true at ok
      have q := Bool.and_eq_true_iff.mp ok
      exact congrArg₂ Term55.sub (h0 _ q.1) (h1 _ q.2)
    | _ => exact False.elim (Bool.false_ne_true ok)
  | div x0 x1 h0 h1 =>
    cases y with
    | div y0 y1 =>
      change (same x0 y0 && same x1 y1) = true at ok
      have q := Bool.and_eq_true_iff.mp ok
      exact congrArg₂ Term55.div (h0 _ q.1) (h1 _ q.2)
    | _ => exact False.elim (Bool.false_ne_true ok)
  | pow x0 n h0 =>
    cases y with
    | pow y0 m =>
      change (same x0 y0 && n == m) = true at ok
      have q := Bool.and_eq_true_iff.mp ok
      exact congrArg₂ Term55.pow (h0 _ q.1) (beq_iff_eq.mp q.2)
    | _ => exact False.elim (Bool.false_ne_true ok)

set_option maxHeartbeats 40000000

set_option maxRecDepth 180000

theorem generatedR0 : clean Left.L376 = outR0W0q := same_spec _ _ (by decide +kernel)
theorem generatedR1 : rate outR0W0q = outR1W0q := same_spec _ _ (by decide +kernel)
theorem generatedR2 : rate outR1W0q = outR2W0q := same_spec _ _ (by decide +kernel)
theorem generatedR3 : rate outR2W0q = outR3W0q := same_spec _ _ (by decide +kernel)
theorem generatedY0 : clean Left.L1227 = outY0W0q := same_spec _ _ (by decide +kernel)
theorem generatedY1 : rate outY0W0q = outY1W0q := same_spec _ _ (by decide +kernel)
theorem generatedY2 : rate outY1W0q = outY2W0q := same_spec _ _ (by decide +kernel)
theorem generatedX0 : clean Left.L1117 = outX0W0q := same_spec _ _ (by decide +kernel)
theorem generatedX1 : rate outX0W0q = outX1W0q := same_spec _ _ (by decide +kernel)
theorem generatedF2 : clean rawF2W0n = outF2W0q := same_spec _ _ (by decide +kernel)




end RewriteW0q
end QSR.Integration.Ord.AxisField.Lower

