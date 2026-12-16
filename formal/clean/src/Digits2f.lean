import Mask2f
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 65000000
set_option maxRecDepth 36000


/-- Recover each digit of a sequence presented by carry-free steps. -/
theorem recover2f (s d : ℕ → ℕ) (step : ∀ j, s j = d j + 16777216 * s (j+1))
    (small : ∀ j, d j < 16777216) (j : ℕ) : dig2f (s 0) j = d j := by
  have eq (i : ℕ) : s 0 / 16777216^i = s i := by
    induction i with
    | zero => rw [pow_zero,Nat.div_one]
    | succ i ih =>
      rw [pow_succ,← Nat.div_div_eq_div_mul,ih,step i,Nat.add_mul_div_left _ _ (by decide),
        Nat.div_eq_of_lt (small i),Nat.zero_add]
  unfold dig2f
  rw [eq,step j,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (small j)]

theorem split2f (x j : ℕ) :
    x / 16777216^j = dig2f x j + 16777216 * (x / 16777216^(j+1)) := by
  unfold dig2f
  rw [pow_succ,← Nat.div_div_eq_div_mul,Nat.mod_add_div]

theorem dot_split2f (u : MonW2e) (v : MonW2e → ℕ) (r : NR2f) (j : ℕ) :
    dot2f u (fun m => v m / 16777216^j) r =
      dot2f u (fun m => dig2f (v m) j) r +
        16777216 * dot2f u (fun m => v m / 16777216^(j+1)) r := by
  induction r with
  | nil => rfl
  | cons z r ih =>
    change z.1 * (v (u+z.2) / 16777216^j) + dot2f u (fun m => v m / 16777216^j) r =
      z.1 * dig2f (v (u+z.2)) j + dot2f u (fun m => dig2f (v m) j) r +
      16777216 * (z.1 * (v (u+z.2) / 16777216^(j+1)) +
        dot2f u (fun m => v m / 16777216^(j+1)) r)
    rw [ih,split2f (v (u+z.2)) j]
    ring

theorem dot_bound2f (u : MonW2e) (d : MonW2e → ℕ) (r : NR2f)
    (bound : ∀ m, d m < 256) :
    dot2f u d r ≤ dot2f u (fun _ => 1) r * 256 := by
  induction r with
  | nil => exact Nat.le_refl 0
  | cons z r ih =>
    change z.1 * d (u+z.2) + dot2f u d r ≤ (z.1 * 1 + dot2f u (fun _ => 1) r) * 256
    rw [Nat.add_mul,Nat.mul_one]
    exact Nat.add_le_add (Nat.mul_le_mul_left _ (bound _).le) ih

theorem dot_dig2f (u : MonW2e) (v : MonW2e → ℕ) (r : NR2f)
    (hv : ∀ m l, dig2f (v m) l < 256) (hr : dot2f u (fun _ => 1) r ≤ 5000) (j : ℕ) :
    dig2f (dot2f u v r) j = dot2f u (fun m => dig2f (v m) j) r := by
  have eq := recover2f (fun l => dot2f u (fun m => v m / 16777216^l) r)
    (fun l => dot2f u (fun m => dig2f (v m) l) r)
    (dot_split2f u v r) (fun l => by
      dsimp only
      have b := dot_bound2f u (fun m => dig2f (v m) l) r (fun m => hv m l)
      omega) j
  simpa only [pow_zero,Nat.div_one] using eq

theorem pow_dig2f (i j : ℕ) :
    dig2f (16777216^i) j = if i=j then 1 else 0 := by
  unfold dig2f
  induction i generalizing j with
  | zero =>
    cases j with
    | zero => decide
    | succ j =>
      have h : 0 < (16777216:ℕ)^j := by positivity
      rw [pow_zero,pow_succ,Nat.div_eq_of_lt (by omega),Nat.zero_mod,if_neg (by omega)]
  | succ i ih =>
    cases j with
    | zero =>
      rw [pow_zero,Nat.div_one,pow_succ,Nat.mul_mod_left,if_neg (by omega)]
    | succ j =>
      rw [pow_succ,pow_succ,Nat.mul_div_mul_right _ _ (by decide),ih j]
      simp only [Nat.succ.injEq]

theorem basis_dig2f (k i j : ℕ) (hk : ∀ l, dig2f k l < 65536) :
    dig2f (16777216^i + 101*k) j = (if i=j then 1 else 0) + 101*dig2f k j := by
  have eq := recover2f (fun l => 16777216^i / 16777216^l + 101 * (k / 16777216^l))
    (fun l => dig2f (16777216^i) l + 101 * dig2f k l)
    (fun l => by
      dsimp only
      rw [split2f (16777216^i) l,split2f k l]
      ring)
    (fun l => by
      dsimp only
      rw [pow_dig2f]
      have b := hk l
      split <;> omega) j
  simpa only [pow_zero,Nat.div_one,pow_dig2f] using eq

theorem digits2f (u : MonW2e) (v : MonW2e → ℕ) (r : NR2f) (k i j : ℕ)
    (hv : ∀ m l, dig2f (v m) l < 256)
    (hr : dot2f u (fun _ => 1) r ≤ 5000)
    (hk : ∀ l, dig2f k l < 65536)
    (he : dot2f u v r = 16777216^i + 101*k) :
    (dot2f u (fun m => dig2f (v m) j) r : ZMod 101) = if i=j then 1 else 0 := by
  have zero : ((101:ℕ) : ZMod 101) = 0 := by decide
  rw [← dot_dig2f u v r hv hr j,he,basis_dig2f k i j hk,Nat.cast_add,Nat.cast_mul,
    zero,zero_mul,add_zero]
  split <;> simp

end QSR.Integration.Ord.AxisField.Lower


