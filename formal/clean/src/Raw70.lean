import Raw68
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 6500000
set_option maxRecDepth 12000

noncomputable def speed70 (i : ℕ) : ℕ :=
  if 17 ≤ i ∧ i ≤ 22 then i-16 else if 23 ≤ i ∧ i ≤ 28 then i-23 else
  if i=34 then 7 else if i=35 then 6 else 0

noncomputable def strict70 (n j d : ℕ) (m : ℕ) : Bool :=
  let a := cost63 wt68 m 36
  let b := cost63 speed70 m 36
  Nat.ble a n && Nat.ble b j && Nat.ble (a + 2*b + 2*d + 1) (n + 2*j)

noncomputable def inside70 (n j d : ℕ) : Raw → Bool :=
  @Raw.rec (fun _ => Bool) true (fun m _ _ r => strict70 n j d m && r)

noncomputable def check70 (n j d : ℕ) (p : Pack.Data) : Bool :=
  p.ok && inside70 (n+p.d) j d p.p

variable {F : Type} [Field F] {O : ValuationSubring F} {t η l : F}
    {σ : ℕ → F} {n j d m : ℕ} {p : Raw}

theorem gap70 (st : Reduces O t 0) (se : Reduces O η 0) (_nl : l ≠ 0)
    (lt : t^2/l ∈ O) (le : η/l ∈ O) {i b : ℕ} (gap : 2*d < i + 2*b) :
    Reduces O (t^i * η^b / l^d) 0 := by
  by_cases hd : d ≤ b
  · have eq : t^i * η^b / l^d = (t^i * η^(b-d)) * (η/l)^d := by
      rw [div_pow,← mul_div_assoc, mul_assoc,← pow_add,Nat.sub_add_cancel hd]
    rw [eq]
    have z := ((st.pow i).mul (se.pow (b-d))).mul (Reduces.self (⟨_,O.pow_mem le d⟩ : O))
    rcases eq_or_ne i 0 with hi|hi
    · rwa [zero_pow (by omega : b-d ≠ 0),mul_zero,zero_mul] at z
    rwa [zero_pow hi,zero_mul,zero_mul] at z
  have eq : t^i * η^b / l^d =
      t^(i-2*(d-b)) * ((t^2/l)^(d-b) * (η/l)^b) := by
    rw [div_pow,div_pow,div_mul_div_comm,← pow_add,Nat.sub_add_cancel (by omega : b ≤ d),
      ← mul_div_assoc,← mul_assoc,← pow_mul,← pow_add,Nat.sub_add_cancel (by omega : 2*(d-b) ≤ i)]
  rw [eq]
  have mem := O.toSubring.mul_mem (O.pow_mem lt (d-b)) (O.pow_mem le b)
  have z := (st.pow (i-2*(d-b))).mul (Reduces.self (⟨_,mem⟩ : O))
  rwa [zero_pow (by omega : i-2*(d-b) ≠ 0),zero_mul] at z

theorem low_mono70 (st : Reduces O t 0) (se : Reduces O η 0) (nl : l ≠ 0)
    (lt : t^2/l ∈ O) (le : η/l ∈ O)
    (slots : ∀ i : ℕ, i < 36 → t ^ wt68 i * η ^ speed70 i * σ i ∈ O)
    (ok : strict70 n j d m = true) :
    Reduces O (t^n * η^j / l^d * Pack.value σ m) 0 := by
  have prod : t^(cost63 wt68 m 36) * η^(cost63 speed70 m 36) * Pack.value σ m ∈ O := by
    have a : ∏ i ∈ Finset.range 36, (t ^ wt68 i * η ^ speed70 i * σ i)^digit m i ∈ O := by
      apply O.prod_mem
      intro i hi
      exact O.pow_mem (slots i (Finset.mem_range.mp hi)) _
    simp only [mul_pow,← pow_mul,Finset.prod_mul_distrib,Finset.prod_pow_eq_pow_sum] at a
    rw [cost_sumx,cost_sumx]
    exact a
  simp only [strict70,Bool.and_eq_true,Nat.ble_eq] at ok
  let a := cost63 wt68 m 36
  let b := cost63 speed70 m 36
  obtain ⟨⟨ha,hb⟩,hc⟩ := ok
  have z := (gap70 st se nl lt le (d := d) (i := n-a) (b := j-b)
    (by dsimp [a,b];omega)).mul (Reduces.self (⟨_,prod⟩ : O))
  rw [zero_mul] at z
  change Reduces O (t^(n-a) * η^(j-b) / l^d * (t^a * η^b * Pack.value σ m)) 0 at z
  rw [show t^(n-a) * η^(j-b) / l^d * (t^a * η^b * Pack.value σ m) =
      (t^(n-a)*t^a) * (η^(j-b)*η^b) / l^d * Pack.value σ m by ring,
    ← pow_add,← pow_add,Nat.sub_add_cancel ha,Nat.sub_add_cancel hb] at z
  exact z

end QSR.Integration.Ord.AxisField.Lower
