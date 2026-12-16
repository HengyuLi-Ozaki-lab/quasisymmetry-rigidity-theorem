import SmallT1
import Defs0au
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.Labels0au
open PackT
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 320000000
set_option maxRecDepth 240000
variable {E : Type} [_root_.Field E]

noncomputable def ev (σ : ℕ→E) : Term55 → E :=
  @Term55.rec (fun _ => E) σ (fun n => if n=0 then 0 else if n=1 then 1 else (n:E))
    (fun _ _ a b => a+b) (fun _ _ a b => a*b) (fun _ a => -a)
    (fun _ a => a⁻¹) (fun _ _ => 0) (fun _ _ a b => a-b)
    (fun _ _ a b => a/b) (fun _ n a => a^n)

noncomputable def run (σ : ℕ→PackT.Data) : Term55 → PackT.Data :=
  @Term55.rec (fun _ => PackT.Data) σ PackT.Data.lit
    (fun _ _ a b => a.plus b) (fun _ _ a b => a.mul b) (fun _ a => a.neg)
    (fun _ a => a.inverse) (fun _ _ => PackT.Data.bad) (fun _ _ a b => a.plus b.neg)
    (fun _ _ a b => a.mul b.inverse) (fun _ n a => a.power n)

theorem run_correct [CharZero E] {σ τ : ℕ→E} {g : ℕ→PackT.Data}
    (nz : basis σ≠0) (h : ∀ i, PackT.Correct σ (τ i) (g i)) (t : Term55) :
    PackT.Correct σ (ev τ t) (run g t) := by
  induction t with
  | atom i => exact h i
  | lit n =>
    change PackT.Correct σ (if n=0 then 0 else if n=1 then 1 else (n:E)) (.lit n)
    have e : (if n=0 then 0 else if n=1 then 1 else (n:E))=(n:E) := by
      split_ifs <;> simp [*]
    rw [e]
    exact PackT.Correct.lit _ _
  | add _ _ p q => exact p.plus q
  | mul _ _ p q => exact p.mul q
  | neg _ p => exact p.neg
  | inv _ p => exact p.inverse nz
  | der _ p => intro bad;contradiction
  | sub x y p q =>
    change PackT.Correct σ (ev τ x-ev τ y) _
    rw [sub_eq_add_neg]
    exact p.plus q.neg
  | div x y p q =>
    change PackT.Correct σ (ev τ x/ev τ y) _
    rw [div_eq_mul_inv]
    exact p.mul (q.inverse nz)
  | pow _ _ p => exact p.power _

noncomputable def env (M U X T H L V G : E) (n : ℕ) : E :=
  if n=0 then M else if n=1 then U else if n=2 then X else if n=3 then T else
  if n=4 then H else if n=5 then L else if n=6 then V else if n=7 then G else 0

noncomputable def ref (H L V G : E) : ℕ→E := env 1 0 1 0 H L V G

theorem ref_ne (H L V G : E) : basis (ref H L V G)≠0 :=
  mul_ne_zero one_ne_zero one_ne_zero

noncomputable def test (g : ℕ→Term55) (n : ℕ) (p q : Term55) : Bool :=
  zeroCheck ((run PackT.Data.atom q).plus ((PackT.Data.lit n).mul (run (fun i => run PackT.Data.atom (g i)) p)).neg)

theorem apply_test [CharZero E] (g : ℕ→Term55) (n : ℕ) (p q : Term55)
    (H L V G : E) (e : test g n p q=true)
    (z : ev (fun i => ev (ref H L V G) (g i)) p = 0) : ev (ref H L V G) q=0 := by
  let σ := ref H L V G
  have nz := ref_ne H L V G
  have base := run_correct (σ:=σ) (τ:=σ) (g:=PackT.Data.atom) nz (PackT.Correct.atom σ)
  have sub := run_correct (τ:=fun i => ev σ (g i)) nz (fun i => base (g i)) p
  have all := (base q).plus (((PackT.Correct.lit σ n).mul sub).neg)
  change ev (fun i => ev σ (g i)) p=0 at z
  rw [z,mul_zero,neg_zero,add_zero] at all
  exact zero_spec all nz e

end QSR.Integration.Ord.AxisField.Lower.Labels0au
