import TruncateGg

noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.FastGg
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Time0s Time0t EndW0r FaceZ PackT FastGf
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 170000000
set_option maxRecDepth 145000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {co : ConstantsIn O}

section Eval
variable {F : Type} [Field F]

noncomputable def value (σ : ℕ → F) : Term55 → F :=
  @Term55.rec (fun _ => F) σ (fun n => (n:F))
    (fun _ _ a b => a+b) (fun _ _ a b => a*b) (fun _ a => -a)
    (fun _ a => a⁻¹) (fun _ _ => 0) (fun _ _ a b => a-b)
    (fun _ _ a b => a/b) (fun _ n a => a^n)

theorem value_spec [CharZero F] (σ : ℕ → F) (nz : basis σ≠0) (x : Term55) :
    Correct σ (value σ x) (runCode x) := by
  induction x with
  | atom i => exact Correct.atom _ i
  | lit n => exact Correct.lit _ n
  | add _ _ a b => exact a.plus b
  | mul _ _ a b => exact a.mul b
  | neg _ a => exact a.neg
  | inv _ a => exact a.inverse nz
  | der _ a => intro f;contradiction
  | sub x y a b =>
    change Correct _ (value σ x - value σ y) _
    rw [sub_eq_add_neg]
    exact a.plus b.neg
  | div x y a b =>
    change Correct _ (value σ x / value σ y) _
    rw [div_eq_mul_inv]
    exact a.mul (b.inverse nz)
  | pow x n a => exact a.power n

theorem value_term (σ : ℕ → F) (τ : ℕ → Term55) (p : Expr68) :
    value σ (p.term τ)=p.read (fun i=>value σ (τ i)) := by
  induction p with
  | atom i | lit i => rfl
  | add _ _ a b => exact congrArg₂ (·+·) a b
  | mul _ _ a b => exact congrArg₂ (·*·) a b
  | neg _ a => exact congrArg Neg.neg a
  | pow _ n a => exact congrArg (fun z=>z^n) a

noncomputable def check (old new : Expr68) (τ υ : ℕ → Term55) (den : ℕ)
    (sc diff rem : Term55) :=
  zeroCheck (runCode (.sub (.sub (.mul (.lit den) (old.term τ)) (.mul sc (new.term υ))) (.mul diff rem)))

end Eval

theorem check_eq (h : Ready u m) (r : Remaining) (old new : Expr68)
    (τ υ : ℕ → Term55) (den : ℕ) (sc diff rem : Term55) (σ : ℕ → K)
    (nz : basis σ≠0)
    (bind : ∀ i, value σ (τ i)=readW0q h r (coord i))
    (tiny : value σ diff=0)
    (ck : check old new τ υ den sc diff rem=true) :
    den*source h r old = value σ sc * new.read (fun i=>value σ (υ i)) := by
  have eq := zero_spec (value_spec σ nz
    (.sub (.sub (.mul (.lit den) (old.term τ)) (.mul sc (new.term υ))) (.mul diff rem))) nz ck
  have same : value σ (old.term τ) = source h r old := by
    clear eq ck
    induction old with
    | atom i => exact bind i
    | lit i => rfl
    | add _ _ a b => exact congrArg₂ (·+·) a b
    | mul _ _ a b => exact congrArg₂ (·*·) a b
    | neg _ a => exact congrArg Neg.neg a
    | pow _ n a => exact congrArg (fun z=>z^n) a
  change den*value σ (old.term τ)-value σ sc*value σ (new.term υ)-value σ diff*value σ rem=0 at eq
  rw [tiny,zero_mul,sub_zero,same,value_term] at eq
  exact sub_eq_zero.mp eq

end QSR.Integration.Ord.AxisField.Lower.FastGg
