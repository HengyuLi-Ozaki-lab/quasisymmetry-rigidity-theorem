import ReadW0q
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

noncomputable def nil : Term55 := .lit 0
noncomputable def isNil : Term55 → Bool :=
  @Term55.rec (fun _ => Bool) (fun _ => false) (fun n => n == 0) (fun _ _ _ _ => false) (fun _ _ _ _ => false) (fun _ _ => false) (fun _ _ => false) (fun _ _ => false) (fun _ _ _ _ => false) (fun _ _ _ _ => false) (fun _ _ _ => false)
noncomputable def plus (u v : Term55) : Term55 :=
  if isNil u then v else if isNil v then u else .add u v
noncomputable def times (u v : Term55) : Term55 :=
  if isNil u || isNil v then nil else .mul u v
noncomputable def minus (u v : Term55) : Term55 :=
  if isNil v then u else .sub u v
noncomputable def over (u v : Term55) : Term55 :=
  if isNil u then nil else .div u v
noncomputable def negative (u : Term55) : Term55 :=
  if isNil u then nil else .neg u

noncomputable def shearRate : Term55 :=
  .sub (.add (.sub (.neg (.pow (.atom 41) 2)) (.mul (.atom 2) (.atom 3)))
        (.div (.mul (.atom 2) (.sub (.atom 4) (.mul (.lit 2) (.atom 52)))) (.pow (.atom 0) 2)))
       (.div (.pow (.atom 2) 2) (.pow (.atom 0) 4))

/-- At the last slot of either chain, leave the derivative in place.
No arithmetic tree used at the ten roots reaches that case. -/
noncomputable def dAtom (n : ℕ) : Term55 :=
  if n = 0 then .mul (.atom 0) (.atom 42) else
  if n = 41 then shearRate else
  if (42 ≤ n ∧ n ≤ 50) ∨ (52 ≤ n ∧ n ≤ 60) then .atom (n+1) else
  if (2 ≤ n ∧ n ≤ 16) ∨ (29 ≤ n ∧ n ≤ 33) ∨ (36 ≤ n ∧ n ≤ 40) then nil else
  .der (.atom n)

noncomputable def rate : Term55 → Term55 :=
  @Term55.rec (fun _ => Term55)
    dAtom (fun _ => nil)
    (fun _ _ x y => plus x y)
    (fun a b x y => plus (times x b) (times a y))
    (fun _ x => negative x)
    (fun a _ => .der (.inv a))
    (fun a _ => .der (.der a))
    (fun _ _ x y => minus x y)
    (fun a b x y => over (minus x (times (.div a b) y)) b)
    (fun a n x => if n=0 then nil else times (.mul (.lit n) (.pow a (n-1))) x)

noncomputable def copyAtom (n : ℕ) : Term55 :=
  if n = 1 then .div (.atom 41) (.atom 2) else
  if n < 41 then .atom n else nil

noncomputable def clean : Term55 → Term55 :=
  @Term55.rec (fun _ => Term55) copyAtom Term55.lit
    (fun _ _ x y => .add x y) (fun _ _ x y => .mul x y)
    (fun _ x => .neg x) (fun _ x => .inv x) (fun _ x => rate x)
    (fun _ _ x y => .sub x y) (fun _ _ x y => .div x y)
    (fun _ n x => .pow x n)


end RewriteW0q
end QSR.Integration.Ord.AxisField.Lower
