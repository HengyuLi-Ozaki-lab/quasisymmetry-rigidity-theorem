import RowsZ
import Final0as
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.Scale0at
open QSR.Target QSR.LocalJet Third IsLocalRing Fast PackT FaceZ Normal0as
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 240000000
set_option maxRecDepth 230000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K}
variable {κ f y π : ResidueField O}
variable {s : K} {σ : ℕ→K}

noncomputable def wt (n : ℕ) := if n=0 then 1 else if n<52 then n-41 else n-52

noncomputable def label (n : ℕ) : Term55 :=
  if n=0 then .lit 1 else if (2≤n ∧ n≤16) ∨ (41≤n ∧ n≤61) then .atom n else .lit 0

noncomputable def grid (σ : ℕ→K) (s : K) (n : ℕ) : K :=
  s^(wt n)*pval σ (label n)

noncomputable def erase : Term55 → Term55 :=
  @Term55.rec (fun _ => Term55) label Term55.lit
    (fun _ _ => .add) (fun _ _ => .mul) (fun _ => .neg)
    (fun _ => .inv) (fun _ => .der)
    (fun _ _ => .sub) (fun _ _ => .div) (fun _ n a => .pow a n)

noncomputable def grade : Term55 → ℕ :=
  @Term55.rec (fun _ => ℕ) wt (fun _ => 0)
    (fun _ _ a _ => a) (fun _ _ a b => a+b) (fun _ a => a)
    (fun _ a => a) (fun _ a => a)
    (fun _ _ a _ => a) (fun _ _ a b => a+b) (fun _ n a => a*n)

noncomputable def valid : Term55 → Bool :=
  @Term55.rec (fun _ => Bool) (fun _ => true) (fun _ => true)
    (fun x y a b => (a && b) && grade x == grade y) (fun _ _ a b => a && b) (fun _ a => a)
    (fun _ _ => false) (fun _ _ => false)
    (fun x y a b => (a && b) && grade x == grade y) (fun _ _ _ _ => false) (fun _ _ a => a)

theorem uniform (σ : ℕ→K) (s : K) (t : Term55) (ok : valid t=true) :
    pval (grid σ s) t = s^grade t*pval σ (erase t) := by
  induction t with
  | atom => rfl
  | lit n =>
    change (n:K)=s^0*(n:K)
    rw [pow_zero,one_mul]
  | add x y hx hy =>
    change ((valid x && valid y) && grade x == grade y) = true at ok
    simp only [Bool.and_eq_true_iff,beq_iff_eq] at ok
    change pval _ x+pval _ y=s^grade x*(pval _ (erase x)+pval _ (erase y))
    rw [hx ok.1.1,hy ok.1.2,ok.2,mul_add]
  | sub x y hx hy =>
    change ((valid x && valid y) && grade x == grade y) = true at ok
    simp only [Bool.and_eq_true_iff,beq_iff_eq] at ok
    change pval _ x-pval _ y=s^grade x*(pval _ (erase x)-pval _ (erase y))
    rw [hx ok.1.1,hy ok.1.2,ok.2,mul_sub]
  | mul x y hx hy =>
    obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp (show (valid x && valid y)=true from ok)
    change pval _ x*pval _ y=s^(grade x+grade y)*(pval _ (erase x)*pval _ (erase y))
    rw [hx a,hy b,pow_add]
    ring
  | neg x hx =>
    change -pval _ x=s^grade x*(-pval _ (erase x))
    rw [hx ok,mul_neg]
  | pow x n hx =>
    change pval _ x^n=s^(grade x*n)*(pval _ (erase x))^n
    rw [hx ok,pow_mul,mul_pow]
  | div | inv | der => exact False.elim (Bool.false_ne_true ok)

end QSR.Integration.Ord.AxisField.Lower.Scale0at
