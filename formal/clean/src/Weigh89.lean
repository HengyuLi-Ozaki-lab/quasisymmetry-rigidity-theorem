import Cost89
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 750000
set_option maxRecDepth 12000

variable {F : Type} [Field F] {R : ValuationSubring F} {t β : F}
    {v : ℕ → F} {J m b d : ℕ}

def Cap89 (R : ValuationSubring F) (t β : F) (v : ℕ → F) : Prop :=
  ∀ i : ℕ, i<36 → t^wt77 i * β^exp86 i * (t^2*β)^speed77 i * v i ∈ R

theorem product89 (slots : Cap89 R t β v) (m : ℕ) :
    t^(cost63 wt77 m 36) * β^(cost63 exp86 m 36) * (t^2*β)^(cost63 speed77 m 36) *
      Pack.value v m ∈ R := by
  have raw : ∏ i ∈ Finset.range 36,
      (t^wt77 i * β^exp86 i * (t^2*β)^speed77 i * v i)^digit m i ∈ R :=
    R.prod_mem fun i hi => R.pow_mem (slots i (Finset.mem_range.mp hi)) _
  generalize (t^2*β) = e at raw ⊢
  simp only [mul_pow,← pow_mul,Finset.prod_mul_distrib,
      Finset.prod_pow_eq_pow_sum] at raw
  simp only [cost_sumx,Pack.value]
  exact raw

theorem mono89 (st : Reduces R t 0) (sb : Reduces R β 0)
    (slots : Cap89 R t β v) (cap : Good b m) (lim : 36*6*b<65536)
    (ok : weight89 J d m = true) :
    Reduces R ((t^2*β)^J * t^d * Pack.value v m) 0 := by
  have ce : ∀ i, i<36 → exp86 i ≤ 6 := by intro i _;unfold exp86 tag84;split_ifs <;> decide
  unfold weight89 at ok
  rw [dot_eq85 cap lim cap_speed85,dot_eq85 cap lim cap_wt85,dot_eq85 cap lim ce] at ok
  let a := cost63 wt77 m 36
  let B := cost63 exp86 m 36
  let c := cost63 speed77 m 36
  let i := 2*J+d-(a+2*c)
  let z := J-(B+c)
  change (Nat.ble (a+2*c) (2*J+d) && Nat.ble (B+c) J &&
    (Nat.ble (a+2*c+1) (2*J+d) || Nat.ble (B+c+1) J)) = true at ok
  simp only [Bool.and_eq_true,Bool.or_eq_true,Nat.ble_eq] at ok
  have low : Reduces R (t^i * β^z) 0 := by
    have q := (st.pow i).mul (sb.pow z)
    rcases ok.2 with lt|lt
    · rwa [zero_pow (by unfold i; omega : i ≠ 0),zero_mul] at q
    · rwa [zero_pow (by unfold z; omega : z ≠ 0),mul_zero] at q
  have q := low.mul (Reduces.self (⟨_,product89 slots m⟩ : R))
  rw [zero_mul] at q
  change Reduces R (t^i*β^z*(t^a*β^B*(t^2*β)^c*Pack.value v m)) 0 at q
  have e : i+(a+2*c)=2*J+d := Nat.sub_add_cancel ok.1.1
  have f : z+(B+c)=J := Nat.sub_add_cancel ok.1.2
  rw [show (t^2*β)^J*t^d*Pack.value v m = t^(2*J+d)*β^J*Pack.value v m by
        rw [mul_pow,← pow_mul,pow_add];ring,
      ← e,← f]
  simp only [pow_add]
  rw [mul_pow,← pow_mul] at q
  convert q using 1
  ring

end QSR.Integration.Ord.AxisField.Lower
