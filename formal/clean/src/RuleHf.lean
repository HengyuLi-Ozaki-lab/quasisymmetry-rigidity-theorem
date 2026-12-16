import RemHf
import Final0au
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.Series0ax
open PackT Taylor0av First0aw Labels0au
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 320000000
set_option maxRecDepth 240000
variable {E : Type} [_root_.Field E] [CharZero E] {σ : ℕ → E}

noncomputable def varsHf (n : ℕ) : Term55 :=
  if n=0 then .mul (.atom 2) (.pow bcode 3) else
  if n=1 then .mul (.pow bcode 2) (.atom 1) else
  if n=2 then .atom 5 else
  if n=3 then .mul bcode (.atom 13) else
  if n=4 then .mul bcode (.atom 4) else
  if n=5 then .mul bcode (.atom 3) else
  if n=6 then .mul (.pow bcode 3) (.atom 14) else
  if n=7 then .div (.mul (.pow bcode 3) (.atom 15)) (.atom 0) else .lit 0

noncomputable def normHf (σ : ℕ→E) : ℕ→E :=
  let a := σ 2
  let w := σ 0
  let b := -2*w^2/a
  env (a*b^3) (b^2*σ 1) (σ 5) (b*σ 13) (b*σ 4) (b*σ 3) (b^3*σ 14) (b^3*σ 15/w)

theorem normHf_eq (σ : ℕ→E) : (fun i => ev σ (varsHf i)) = normHf σ := by
  funext i
  unfold varsHf normHf env
  split_ifs <;> rfl

noncomputable def denomHf (d n : ℕ) : Term55 :=
  .mul (.mul (.lit d) (varsHf 0)) (.pow bcode n)

noncomputable def checkHf (r q : Term55) (d n p : ℕ) : Bool :=
  let left := run PackT.Data.atom (.mul (denomHf d n) r)
  let right := (run PackT.Data.atom (weight 6144 3 p)).mul
    (run (fun i => run PackT.Data.atom (varsHf i)) q)
  zeroCheck (left.plus right.neg)

theorem fromHf (f : Fact σ) {r q : Term55} {d n p : ℕ} (hr : ev σ r=0)
    (c : checkHf r q d n p=true) : ev (normHf σ) q=0 := by
  have actual := run_correct (τ:=σ) f.nz (base σ)
  have out := run_correct (τ:=fun i => ev σ (varsHf i)) f.nz (fun i => actual (varsHf i)) q
  have e := zero_spec ((actual (.mul (denomHf d n) r)).plus
    (((actual (weight 6144 3 p)).mul out).neg)) f.nz c
  change ev σ (denomHf d n) * ev σ r + -(ev σ (weight 6144 3 p) * ev (fun i => ev σ (varsHf i)) q) = 0 at e
  rw [hr,mul_zero,zero_add,neg_eq_zero,normHf_eq] at e
  refine (mul_eq_zero.mp e).resolve_left ?_
  change (6144:E)*σ 2^3*σ 0^p ≠ 0
  exact mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ (right_ne_zero_of_mul f.nz)))
    (pow_ne_zero _ (left_ne_zero_of_mul f.nz))

end QSR.Integration.Ord.AxisField.Lower.Series0ax
