import Defs0au
import EvalT1
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.Labels0au.CheckHa
open PackT
set_option maxHeartbeats 10000000
set_option synthInstance.maxHeartbeats 320000
set_option maxRecDepth 50000
section Generic
variable {E : Type} [_root_.Field E] [CharZero E]

noncomputable def digitE (n : ℕ) : E := if n=0 then 0 else if n=1 then 1 else (n:E)
theorem digitE_eq (n : ℕ) : digitE n = (n:E) := by
  unfold digitE
  split_ifs <;> simp_all
noncomputable def eval (σ : ℕ → E) : Term55 → E :=
  @Term55.rec (fun _ => E) σ digitE
    (fun _ _ a b => a+b) (fun _ _ a b => a*b) (fun _ a => -a)
    (fun _ a => a⁻¹) (fun _ _ => 0) (fun _ _ a b => a-b)
    (fun _ _ a b => a/b) (fun _ n a => a^n)

theorem eval_spec (σ : ℕ → E) (nz : basis σ≠0) (x : Term55) :
    Correct σ (eval σ x) (runCode x) := by
  induction x with
  | atom i => exact Correct.atom _ i
  | lit n => rw [show eval σ (.lit n) = digitE n from rfl,digitE_eq]; exact Correct.lit _ n
  | add _ _ a b => exact a.plus b
  | mul _ _ a b => exact a.mul b
  | neg _ a => exact a.neg
  | inv _ a => exact a.inverse nz
  | der _ a => intro f; contradiction
  | sub x y a b =>
    change Correct _ (eval σ x - eval σ y) _
    rw [sub_eq_add_neg]
    exact a.plus b.neg
  | div x y a b =>
    change Correct _ (eval σ x / eval σ y) _
    rw [div_eq_mul_inv]
    exact a.mul (b.inverse nz)
  | pow x n a => exact a.power n


theorem checked (σ : ℕ → E) (nz : basis σ≠0) (z : Term55)
    (c : zeroCheck (runCode z)=true) : eval σ z=0 :=
  zero_spec (eval_spec σ nz z) nz c

end Generic

variable {E : Type} [_root_.Field E] [CharZero E]
noncomputable def point (H L V G : E) (n : ℕ) : E :=
  if n=3 then H else if n=4 then L else if n=5 then V else if n=6 then G else 1
theorem unit (H L V G : E) : basis (point H L V G) ≠ 0 :=
  mul_ne_zero one_ne_zero one_ne_zero

noncomputable def comb (u v w p q r : Term55) : Term55 :=
  .add (.add (.mul u p) (.mul v q)) (.mul w r)
noncomputable def elimination (u v w p q r mu row : Term55) (d j : ℕ) : Bool :=
  zeroCheck (runCode (.sub (comb u v w p q r) (.mul (.lit d) (.mul (.pow mu j) row))))

theorem deduct {σ : ℕ → E} (nz : basis σ ≠ 0) {p q r mu : Term55}
    (pm : eval σ mu ≠ 0) (pp : eval σ p = 0) (pq : eval σ q = 0) (pr : eval σ r = 0)
    {u v w row : Term55} {d j : ℕ} (cert : elimination u v w p q r mu row d j = true)
    (nd : d ≠ 0) : eval σ row = 0 := by
  have he := checked σ nz (.sub (comb u v w p q r) (.mul (.lit d) (.mul (.pow mu j) row))) cert
  change eval σ u * eval σ p + eval σ v * eval σ q + eval σ w * eval σ r -
    digitE d * (eval σ mu ^ j * eval σ row) = 0 at he
  rw [pp,pq,pr,mul_zero,mul_zero,mul_zero,add_zero,add_zero,digitE_eq] at he
  exact (mul_eq_zero.mp ((mul_eq_zero.mp (sub_eq_zero.mp he).symm).resolve_left
    (Nat.cast_ne_zero.mpr nd))).resolve_left (pow_ne_zero _ pm)

noncomputable def finalCheck (a b c d u v w z : Term55) (D : ℕ) : Bool :=
  zeroCheck (runCode (.sub (.add (comb a b c u v w) (.mul d z)) (.lit D)))

theorem impossible {σ : ℕ → E} (nz : basis σ ≠ 0) {u v w z : Term55}
    (pu : eval σ u = 0) (pv : eval σ v = 0) (pw : eval σ w = 0) (pz : eval σ z = 0)
    {a b c d : Term55} {D : ℕ} (cert : finalCheck a b c d u v w z D = true)
    (pD : D ≠ 0) : False := by
  have he := checked σ nz (.sub (.add (comb a b c u v w) (.mul d z)) (.lit D)) cert
  change eval σ a * eval σ u + eval σ b * eval σ v + eval σ c * eval σ w +
    eval σ d * eval σ z - digitE D = 0 at he
  rw [pu,pv,pw,pz,mul_zero,mul_zero,mul_zero,mul_zero,add_zero,add_zero,add_zero,digitE_eq] at he
  exact Nat.cast_ne_zero.mpr pD (sub_eq_zero.mp he).symm

end QSR.Integration.Ord.AxisField.Lower.Labels0au.CheckHa
