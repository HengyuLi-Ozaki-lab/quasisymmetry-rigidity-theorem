import Start66
/-! Retain the exact powers of the two chart variables before taking residues.
The scale s is independent of ε. Neither an inverse of e nor an inverse of ε is used. -/
noncomputable section
namespace QSR.Integration.Ord.AxisField.Fast
open QSR.Target QSR.LocalJet Third IsLocalRing Lower Lower.Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 7000000
set_option maxRecDepth 9000

variable {F : Type} [Field F] {O : ValuationSubring F} {ε e s : F}
  {σ : ℕ → F} {ρ : ℕ → ResidueField O} {t : ResidueField O} {n b m : ℕ}

theorem reduce_prod66 {I : Finset ℕ} {x : ℕ → F} {y : ℕ → ResidueField O}
    (r : ∀ i ∈ I, Reduces O (x i) (y i)) :
    Reduces O (∏ i ∈ I, x i) (∏ i ∈ I, y i) := by
  induction I using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty,Finset.prod_empty]
    exact Reduces.one O
  | @insert i I hi ih =>
    rw [Finset.prod_insert hi,Finset.prod_insert hi]
    exact (r i (Finset.mem_insert_self _ _)).mul
      (ih (fun j hj => r j (Finset.mem_insert_of_mem hj)))

theorem reduce_scaled66 (atp : Scaled66 O ε e s σ ρ) (lim : n < 99) (hw : weight66 m ≤ n) :
    Reduces O ((ε^weight66 m * e^level66 m * Pack.value σ m) / s^count66 m)
      (Pack.value ρ m) := by
  have a : Reduces O (∏ i ∈ Finset.range 36,
      ((ε^order56 6 i * e^level56 6 i * σ i) / s^higher66 i)^digit m i)
      (∏ i ∈ Finset.range 36, (ρ i)^digit m i) := by
    apply reduce_prod66
    intro i hi
    by_cases hz : digit m i = 0
    · rw [hz,pow_zero,pow_zero]
      exact Reduces.one O
    rw [weight66,cost_sumx] at hw
    have le : order56 6 i * digit m i ≤ n :=
      (Finset.single_le_sum (f := fun j => order56 6 j * digit m j)
        (fun _ _ => Nat.zero_le _) hi).trans hw
    have lt := lt_of_le_of_lt ((Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero hz)).trans le) lim
    exact (atp i (Finset.mem_range.mp hi) lt).pow _
  simp only [div_pow,mul_pow,← pow_mul,Finset.prod_div_distrib,Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum] at a
  simp only [weight66,level66,count66,cost_sumx,Pack.value]
  exact a

theorem factor_mono66 (ns : s ≠ 0) (hw : weight66 m ≤ n) (hb : level66 m ≤ b)
    (hd : 1 ≤ depth66 b m) :
    (ε^n * e^b * Pack.value σ m) / s =
      ε^(n-weight66 m) * (e/s)^(b-level66 m) * s^(depth66 b m-1) *
        ((ε^weight66 m * e^level66 m * Pack.value σ m) / s^count66 m) := by
  have esc : ε^(n-weight66 m)*ε^weight66 m = ε^n :=
    by rw [← pow_add,Nat.sub_add_cancel hw]
  have ec : e^(b-level66 m)*e^level66 m = e^b :=
    by rw [← pow_add,Nat.sub_add_cancel hb]
  have sc : s^(depth66 b m-1)*s = s^(b-level66 m)*s^count66 m := by
    rw [← pow_succ,Nat.sub_add_cancel hd,← pow_add,depth66]
  rw [div_pow]
  field_simp
  linear_combination (s^(b-level66 m)*s^count66 m*Pack.value σ m) *
    ((-e^b)*esc + (-ε^(n-weight66 m)*ε^weight66 m)*ec) +
    (-ε^(n-weight66 m)*ε^weight66 m*e^(b-level66 m)*e^level66 m*Pack.value σ m)*sc

theorem reduce_mono66 (st : Reduces O s 0) (ns : s ≠ 0) (he : Reduces O ε 0)
    (ht : Reduces O (e/s) t) (atp : Scaled66 O ε e s σ ρ) (lim : n < 99)
    (hw : weight66 m ≤ n) (hb : level66 m ≤ b) (hd : 1 ≤ depth66 b m) :
    Reduces O ((ε^n * e^b * Pack.value σ m)/s)
      (if weight66 m = n ∧ depth66 b m = 1 then t^(b-level66 m) * Pack.value ρ m else 0) := by
  rw [factor_mono66 ns hw hb hd]
  have a := (((he.pow (n-weight66 m)).mul (ht.pow (b-level66 m))).mul
    (st.pow (depth66 b m-1))).mul (reduce_scaled66 atp lim hw)
  by_cases eq : weight66 m = n
  · by_cases dp : depth66 b m = 1
    · rw [if_pos ⟨eq,dp⟩]
      simpa only [eq,Nat.sub_self,dp,pow_zero,one_mul,mul_one] using a
    · rw [if_neg (fun h => dp h.2)]
      simpa only [zero_pow (by omega : depth66 b m-1 ≠ 0), mul_zero,zero_mul] using a
  · rw [if_neg (fun h => eq h.1)]
    simpa only [zero_pow (by omega : n-weight66 m ≠ 0), zero_mul] using a

end QSR.Integration.Ord.AxisField.Fast
