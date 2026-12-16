import Filter66
/-! Degree-zero and degree-one reductions of the same packed numerator. -/
noncomputable section
namespace QSR.Integration.Ord.AxisField.Fast
open QSR.Target QSR.LocalJet Third IsLocalRing Lower Lower.Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 7000000
set_option maxRecDepth 9000

variable {F : Type} [Field F] {O : ValuationSubring F} {ε e s : F}
  {σ : ℕ → F} {ρ : ℕ → ResidueField O} {t : ResidueField O} {n b m d : ℕ} {p : Raw}

theorem reduce_order66 (st : Reduces O s 0) (ns : s ≠ 0) (he : Reduces O ε 0)
    (ht : Reduces O (e/s) t) (atp : Scaled66 O ε e s σ ρ) (lim : n < 99)
    (dl : d ≤ 1) (hw : weight66 m ≤ n) (hb : level66 m ≤ b) (hd : d ≤ depth66 b m) :
    Reduces O ((ε^n * e^b * Pack.value σ m)/s^d)
      (if weight66 m = n ∧ depth66 b m = d then t^(b-level66 m) * Pack.value ρ m else 0) := by
  rcases Nat.eq_zero_or_pos d with rfl|pos
  · rw [pow_zero,div_one]
    by_cases hy : 1 ≤ depth66 b m
    · have out := (reduce_mono66 st ns he ht atp lim hw hb hy).mul st
      rw [div_mul_cancel₀ _ ns,mul_zero] at out
      rw [if_neg (by omega : ¬ (weight66 m = n ∧ depth66 b m = 0))]
      exact out
    have dp : depth66 b m = 0 := by omega
    have level : b - level66 m = 0 := by unfold depth66 at dp; omega
    have count : count66 m = 0 := by unfold depth66 at dp; omega
    have sc := reduce_scaled66 atp lim hw
    rw [count,pow_zero,div_one,show level66 m = b by omega] at sc
    rw [level,pow_zero,one_mul]
    by_cases eq : weight66 m = n
    · rw [if_pos ⟨eq,dp⟩]
      rwa [eq] at sc
    · rw [if_neg (fun h => eq h.1)]
      have small := (he.pow (n-weight66 m)).mul sc
      rw [← mul_assoc,← mul_assoc,← pow_add,Nat.sub_add_cancel hw,
        zero_pow (by omega : n-weight66 m ≠ 0),zero_mul] at small
      exact small
  · have eqd : d = 1 := by omega
    subst d
    rw [pow_one]
    exact reduce_mono66 st ns he ht atp lim hw hb hd

theorem read_keep66 (n b d j m : ℕ) (z : ℤ) (p : Raw) (ρ : ℕ → F) :
    (keep66 n b d j (.node m z p)).meaning ρ =
      (if (weight66 m = n ∧ depth66 b m = d) ∧ b-level66 m = j then
        (z:F) * Pack.value ρ m else 0) + (keep66 n b d j p).meaning ρ := by
  change Raw.meaning ρ (if selects66 n b d j m then .node m z (keep66 n b d j p)
    else keep66 n b d j p) = _
  simp only [selects66,Bool.and_eq_true,beq_iff_eq]
  split
  · exact Raw.mn _ _ _ _
  · rw [zero_add]

theorem reduce_raw66 (st : Reduces O s 0) (ns : s ≠ 0) (he : Reduces O ε 0)
    (ht : Reduces O (e/s) t) (atp : Scaled66 O ε e s σ ρ) (lim : n < 99)
    (dl : d ≤ 1) (ok : valid66 n b d p = true) :
    Reduces O ((ε^n * e^b * p.meaning σ)/s^d)
      ((keep66 n b d 0 p).meaning ρ + t * (keep66 n b d 1 p).meaning ρ) := by
  induction p with
  | nil =>
    change Reduces O ((ε^n * e^b * 0)/s^d) (0+t*0)
    rw [mul_zero,zero_div,mul_zero,add_zero]
    exact Reduces.zero O
  | node m z p ih =>
    change (Nat.ble (weight66 m) n && Nat.ble (level66 m) b &&
      Nat.ble d (depth66 b m) && valid66 n b d p) = true at ok
    simp only [Bool.and_eq_true,Nat.ble_eq] at ok
    obtain ⟨⟨⟨hw,hb⟩,hd⟩,hp⟩ := ok
    have hz : Reduces O (z:F) (z:ResidueField O) :=
      ⟨(z:O),map_intCast O.subtype z,map_intCast _ _⟩
    have lead := reduce_order66 st ns he ht atp lim dl hw hb hd
    have red := (hz.mul lead).add (ih hp)
    rw [Raw.mn,mul_add,add_div,mul_left_comm _ (z:F),mul_div_assoc,
      read_keep66,read_keep66]
    convert red using 1
    by_cases both : weight66 m = n ∧ depth66 b m = d
    · have j : b-level66 m = 0 ∨ b-level66 m = 1 := by
        have hh := both.2
        unfold depth66 at hh
        omega
      rcases j with h|h <;> simp only [both,h,true_and,if_true,zero_ne_one,
        one_ne_zero,if_false,pow_zero,pow_one] <;> ring
    · simp only [both,false_and,if_false]
      ring

end QSR.Integration.Ord.AxisField.Fast
