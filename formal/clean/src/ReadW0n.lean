import JointCases152
noncomputable section

namespace QSR.Integration.Ord.AxisField.Lower.FourN
open QSR.Target QSR.LocalJet Third IsLocalRing Fast
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 2300000
set_option maxRecDepth 9000
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable (h : Ready u m) (r : Remaining)

/-- Preserve slots 0..35. Slots 36..40 contain the degree-four current. -/
noncomputable def symbolW0n (n : ℕ) : K :=
  if n < 36 then symbol55 h r n else
  if n = 36 then realInclusion (r.f₄ 0) else
  if n = 37 then realInclusion (r.f₄ 1) else
  if n = 38 then realInclusion (r.f₄ 2) else
  if n = 39 then realInclusion (r.f₄ 3) else
  if n = 40 then realInclusion (r.f₄ 4) else
  0

noncomputable def readW0n : Term55 → K :=
  @Term55.rec (fun _ => K) (symbolW0n h r) (fun n => (n:K))
    (fun _ _ a b => a+b) (fun _ _ a b => a*b) (fun _ a => -a)
    (fun _ a => a⁻¹) (fun _ a => δ a)
    (fun _ _ a b => a-b) (fun _ _ a b => a/b) (fun _ n a => a^n)

noncomputable def prior : Term55 → Bool :=
  @Term55.rec (fun _ => Bool) (fun n => decide (n < 36)) (fun _ => true)
    (fun _ _ a b => a && b) (fun _ _ a b => a && b) (fun _ a => a)
    (fun _ a => a) (fun _ a => a)
    (fun _ _ a b => a && b) (fun _ _ a b => a && b) (fun _ _ a => a)

theorem conserve (t : Term55) (ht : prior t = true) :
    readW0n h r t = read55 h r t := by
  induction t with
  | atom n =>
    change decide (n < 36) = true at ht
    exact if_pos (of_decide_eq_true ht)
  | lit n => rfl
  | add x y ix iy =>
    have p := Bool.and_eq_true_iff.mp (show (prior x && prior y) = true from ht)
    exact congrArg₂ (fun a b : K => a+b) (ix p.1) (iy p.2)
  | mul x y ix iy =>
    have p := Bool.and_eq_true_iff.mp (show (prior x && prior y) = true from ht)
    exact congrArg₂ (fun a b : K => a*b) (ix p.1) (iy p.2)
  | neg x ix => exact congrArg (fun a : K => -a) (ix ht)
  | inv x ix => exact congrArg (fun a : K => a⁻¹) (ix ht)
  | der x ix => exact congrArg δ (ix ht)
  | sub x y ix iy =>
    have p := Bool.and_eq_true_iff.mp (show (prior x && prior y) = true from ht)
    exact congrArg₂ (fun a b : K => a-b) (ix p.1) (iy p.2)
  | div x y ix iy =>
    have p := Bool.and_eq_true_iff.mp (show (prior x && prior y) = true from ht)
    exact congrArg₂ (fun a b : K => a/b) (ix p.1) (iy p.2)
  | pow x n ix => exact congrArg (fun a : K => a^n) (ix ht)

end QSR.Integration.Ord.AxisField.Lower.FourN
