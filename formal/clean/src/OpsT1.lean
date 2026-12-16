import DataT1
import FastMulT1
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.PackT
set_option maxHeartbeats 1500000
set_option maxRecDepth 9000
variable {F : Type} [Field F] {σ : ℕ → F}


namespace Data
noncomputable def atom (i : ℕ) : Data :=
  ⟨decide (i < 62),1,0,1,.node (65536^i) 1 .nil⟩

noncomputable def lit (n : ℕ) : Data :=
  ⟨true,0,0,1,.cons 0 n .nil⟩

noncomputable def bad : Data := ⟨false,0,0,0,.nil⟩

noncomputable def mul (a b : Data) : Data :=
  ⟨a.ok && b.ok && decide (a.b+b.b < 65536),a.b+b.b,a.d+b.d,a.s*b.s,a.p.fast b.p⟩

noncomputable def neg (a : Data) : Data :=
  ⟨a.ok && decide (a.b < 65536),a.b,a.d,a.s,.times 0 (-1) a.p⟩

noncomputable def align (a : Data) (d s : ℕ) : Raw :=
  if a.d == d && a.s == s then a.p else
    .times ((d-a.d)*unitCode) (↑(s/a.s : ℕ)) a.p

noncomputable def needed (a : Data) (d : ℕ) : ℕ := (d-a.d)*2+a.b

noncomputable def plus (a b : Data) : Data :=
  let d := max a.d b.d
  let s := Nat.lcm a.s b.s
  let l := max (a.needed d) (b.needed d)
  ⟨a.ok && b.ok && decide (l < 65536),l,d,s,(a.align d s).plus (b.align d s)⟩

noncomputable def power (a : Data) : ℕ → Data :=
  @Nat.rec (fun _ => Data) (lit 1) (fun _ p => a.mul p)
end Data

namespace Correct
variable {x y : F} {a b : Data}

theorem atom (σ : ℕ → F) (i : ℕ) : Correct σ (σ i) (.atom i) := by
  intro hi
  have le : i < 62 := of_decide_eq_true hi
  refine ⟨one_ne_zero,⟨good_atom i le,trivial⟩,?_⟩
  change (1:ℤ) * value σ (65536^i) + (0:F) = σ i * ((1:ℕ):F) * basis σ ^ 0
  rw [value_atom σ i le]
  simp

theorem lit (σ : ℕ → F) (n : ℕ) : Correct σ (n:F) (.lit n) := by
  intro _
  refine ⟨one_ne_zero,?_,?_⟩
  · change Raw.cap 0 (.cons 0 n .nil)
    unfold Raw.cons
    split
    · trivial
    · exact ⟨good_zero,trivial⟩
  · change Raw.meaning σ (.cons 0 n .nil) = (n:F) * ((1:ℕ):F) * basis σ ^ 0
    rw [Raw.cons_spec,value_zero]
    change ((n:ℤ):F)*1 + 0 = _
    simp

theorem mul (ha : Correct σ x a) (hb : Correct σ y b) :
    Correct σ (x*y) (a.mul b) := by
  intro h
  simp only [Data.mul,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨sa,ca,ea⟩ := ha h.1.1
  obtain ⟨sb,cb,eb⟩ := hb h.1.2
  obtain ⟨eq,cap⟩ := Raw.fast_spec σ ca cb h.2
  refine ⟨mul_ne_zero sa sb,cap,?_⟩
  dsimp only [Data.mul]
  rw [eq,ea,eb,pow_add,Nat.cast_mul]
  ring

theorem neg (ha : Correct σ x a) : Correct σ (-x) a.neg := by
  intro h
  simp only [Data.neg,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨s,c,u⟩ := ha h.1
  obtain ⟨e,p⟩ := Raw.times_spec σ good_zero (-1) c (by simpa using h.2)
  rw [zero_add] at p
  refine ⟨s,p,?_⟩
  dsimp only [Data.neg]
  rw [e,u,value_zero]
  simp

theorem align (ha : Correct σ x a) (ok : a.ok = true) {d s : ℕ}
    (hd : a.d ≤ d) (hs : a.s ∣ s) (le : a.needed d < 65536) :
    (a.align d s).cap (a.needed d) ∧
    Raw.meaning σ (a.align d s) = x * (s:F) * basis σ ^ d := by
  obtain ⟨ns,cap,eq⟩ := ha ok
  unfold Data.needed at le ⊢
  unfold Data.align
  split
  · next h =>
    simp only [Bool.and_eq_true,beq_iff_eq] at h
    rw [← h.1,← h.2,Nat.sub_self,zero_mul,zero_add]
    exact ⟨cap,eq⟩
  · obtain ⟨g,h⟩ := shift σ (d-a.d) (by omega)
    obtain ⟨q,p⟩ := Raw.times_spec σ g (↑(s/a.s : ℕ)) cap le
    refine ⟨p,?_⟩
    rw [q,h,eq,Int.cast_natCast]
    have e : ((s / a.s : ℕ):F) * (a.s : F) = (s:F) := by
      rw [← Nat.cast_mul,Nat.div_mul_cancel hs]
    have j : basis σ^(d-a.d) * basis σ^a.d = basis σ^d := by
      rw [← pow_add,Nat.sub_add_cancel hd]
    rw [← e,← j]
    ring

theorem plus (ha : Correct σ x a) (hb : Correct σ y b) :
    Correct σ (x+y) (a.plus b) := by
  intro h
  simp only [Data.plus,Bool.and_eq_true,decide_eq_true_eq,max_lt_iff] at h
  have sa := (ha h.1.1).1
  have sb := (hb h.1.2).1
  obtain ⟨ca,ea⟩ := ha.align h.1.1 (le_max_left _ _) (Nat.dvd_lcm_left a.s b.s) h.2.1
  obtain ⟨cb,eb⟩ := hb.align h.1.2 (le_max_right _ _) (Nat.dvd_lcm_right a.s b.s) h.2.2
  refine ⟨Nat.lcm_ne_zero sa sb,Raw.plus_cap (ca.mono (le_max_left _ _))
    (cb.mono (le_max_right _ _)),?_⟩
  dsimp only [Data.plus]
  rw [Raw.plus_spec,ea,eb,add_mul,add_mul]

theorem power (ha : Correct σ x a) (n : ℕ) : Correct σ (x^n) (a.power n) := by
  induction n with
  | zero => rw [pow_zero]; simpa only [Nat.cast_one] using lit σ 1
  | succ n ih => rw [pow_succ'];exact ha.mul ih
end Correct

end QSR.Integration.Ord.AxisField.Lower.PackT
