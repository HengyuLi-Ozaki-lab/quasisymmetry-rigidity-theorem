import SmallCodeT1
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 1600000000
set_option maxRecDepth 250000
attribute [local instance] czW1f
namespace PackT

noncomputable def isInvT1 : Term55 → Bool :=
  @Term55.rec (fun _ => Bool) (fun n => n == 16) (fun _ => false)
    (fun _ _ _ _ => false) (fun _ _ _ _ => false) (fun _ _ => false)
    (fun _ _ => false) (fun _ _ => false)
    (fun _ _ _ _ => false) (fun _ _ _ _ => false) (fun _ _ _ => false)

noncomputable def displayT1 {F : Type} [Field F] (σ : ℕ → F) (a : F) : Term55 → F :=
  @Term55.rec (fun _ => F) σ (fun n => if n=0 then 0 else if n=1 then 1 else (n:F))
    (fun _ _ x y => x+y) (fun _ z x y => if isInvT1 z then x/a else x*y)
    (fun _ x => -x) (fun _ x => x⁻¹) (fun _ _ => 0)
    (fun _ _ x y => x-y) (fun _ _ x y => x/y) (fun _ n x => x^n)

theorem display_eqT1 {σ : ℕ → K} {a : K} (eq : σ 16=a⁻¹) (t : Term55) :
    displayT1 σ a t = pval σ t := by
  induction t with
  | atom => rfl
  | lit n =>
    change (if n=0 then (0:K) else if n=1 then (1:K) else (n:K))=(n:K)
    split
    · subst n; exact Nat.cast_zero.symm
    · split
      · subst n; exact Nat.cast_one.symm
      · rfl
  | add x y h k => exact congrArg₂ (fun x y : K => x+y) h k
  | sub x y h k => exact congrArg₂ (fun x y : K => x-y) h k
  | div x y h k => exact congrArg₂ (fun x y : K => x/y) h k
  | mul x y h k =>
    change (if isInvT1 y then displayT1 σ a x/a else displayT1 σ a x*displayT1 σ a y) =
      pval σ x*pval σ y
    rw [h,k]
    split
    · next z =>
      cases y <;> try exact False.elim (Bool.false_ne_true z)
      next n =>
        change (n == 16) = true at z
        have n16 : n=16 := beq_iff_eq.mp z
        subst n
        change pval σ x/a=pval σ x*σ 16
        rw [eq,div_eq_mul_inv]
    · rfl
  | neg x h => exact congrArg (fun x : K => -x) h
  | inv x h => exact congrArg (fun x : K => x⁻¹) h
  | pow x n h => exact congrArg (fun x : K => x^n) h
  | der => rfl

end PackT
end QSR.Integration.Ord.AxisField.Lower
