import Raw68
import Terms68
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 6500000
set_option maxRecDepth 12000

inductive Expr68 where
  | atom (i : ℕ)
  | lit (n : ℕ)
  | neg (f : Expr68)
  | mul (f g : Expr68)
  | add (f g : Expr68)
  | pow (f : Expr68) (n : ℕ)

noncomputable def Expr68.read {F : Type} [CommRing F] (ρ : ℕ → F) : Expr68 → F :=
  @Expr68.rec (fun _ => F) ρ (fun n => (n:F)) (fun _ a => -a) (fun _ _ a b => a*b)
    (fun _ _ a b => a+b) (fun _ n a => a^n)

noncomputable def Expr68.term (τ : ℕ → Term55) : Expr68 → Term55 :=
  @Expr68.rec (fun _ => Term55) τ .lit (fun _ a => .neg a) (fun _ _ a b => .mul a b)
    (fun _ _ a b => .add a b) (fun _ n a => .pow a n)

variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable (h : Ready u m) (r : Remaining) {O : ValuationSubring K}

theorem eval_reduces68 {τ : ℕ → Term55} {ρ : ℕ → ResidueField O}
    (map : ∀ i, Reduces O (read55 h r (τ i)) (ρ i)) (f : Expr68) :
    Reduces O (read55 h r (f.term τ)) (f.read ρ) := by
  induction f with
  | atom i => exact map i
  | lit n => exact ⟨(n:O),map_natCast O.subtype _,map_natCast _ _⟩
  | neg _ ih => exact ih.neg
  | add _ _ ih jh => exact ih.add jh
  | mul _ _ ih jh => exact ih.mul jh
  | pow _ n ih => exact ih.pow n

noncomputable def source68 (i : ℕ) : Term55 :=
  Nat.casesOn (motive := fun _ => Term55) i (.mul (.atom 2) (.atom 3)) (fun i =>
    Nat.casesOn (motive := fun _ => Term55) i (.mul (.atom 2) (.atom 1)) (fun i =>
    Nat.casesOn (motive := fun _ => Term55) i (.mul (.inv (.atom 0)) (.atom 17)) (fun i =>
    Nat.casesOn (motive := fun _ => Term55) i (.mul (.inv (.atom 0)) (.atom 18)) (fun i =>
    Nat.casesOn (motive := fun _ => Term55) i (.mul (.inv (.atom 0)) (.atom 19)) (fun i =>
    Nat.casesOn (motive := fun _ => Term55) i (.mul (.atom 2) (.atom 23)) (fun i =>
    Nat.casesOn (motive := fun _ => Term55) i (.mul (.atom 2) (.atom 24)) (fun i =>
    Nat.casesOn (motive := fun _ => Term55) i (.mul (.atom 2) (.atom 25)) (fun _ =>
    .mul (.atom 2) (.atom 26)))))))))

noncomputable def checkFace68 (n d b : ℕ) (t : Term55) (f : Expr68) : Bool :=
  check68 n (runCode (.sub (.mul (.mul (.lit b) (.pow (.atom 2) d)) t)
    (.mul (.pow (.atom 0) n) (f.term source68))))

theorem transfer68 (co : ConstantsIn O) (small : Reduces O (k h)⁻¹ 0)
    (slots : ∀ i : ℕ, i < 36 → (k h)⁻¹ ^ wt68 i * symbol55 h r i ∈ O)
    {ρ : ℕ → ResidueField O} (map : ∀ i, Reduces O (read55 h r (source68 i)) (ρ i))
    (n d b : ℕ) (t : Term55) (f : Expr68) (z : read55 h r t = 0)
    (cert : checkFace68 n d b t f = true) : f.read ρ = 0 := by
  have lo := low68 h r co small slots n _ cert
  change Reduces O ((k h)⁻¹ ^ n * (((b:K)*(realInclusion m.a)^d) * read55 h r t -
    (k h)^n * read55 h r (f.term source68))) 0 at lo
  have nk : k h ≠ 0 := inc_ne (curvature_nonzero h)
  rw [z,mul_zero,zero_sub,mul_neg,← mul_assoc,← mul_pow,inv_mul_cancel₀ nk,one_pow,one_mul] at lo
  have v := (eval_reduces68 h r map f).neg.unique lo
  exact neg_eq_zero.mp v

end QSR.Integration.Ord.AxisField.Lower
