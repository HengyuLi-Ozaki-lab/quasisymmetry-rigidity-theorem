import AssemblyW0
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 9600000
set_option maxRecDepth 18000

noncomputable def wD0b (i : ℕ) : ℕ :=
  if 23 ≤ i ∧ i ≤ 28 then i-22 else if i=35 then 7 else 0

noncomputable def good0b (n l m : ℕ) : Bool :=
  let d := cost63 wD0b m 36
  let q := cost63 wtjW0 m 36
  Nat.ble d n && Nat.ble (d+q+1) (n+l)

noncomputable def inside0b (n l : ℕ) : Raw → Bool :=
  @Raw.rec (fun _ => Bool) true (fun i _ _ b => good0b n l i && b)

noncomputable def check0b (n l : ℕ) (p : Pack.Data) : Bool :=
  p.ok && inside0b n l p.p

variable {F : Type} [Field F] {O : ValuationSubring F} {t e : F}
    {σ : ℕ → F} {n l : ℕ}

theorem mono0b {m : ℕ} (st : Reduces O t 0) (se : Reduces O e 0)
    (ne : e ≠ 0) (bd : t/e ∈ O)
    (slots : ∀ i : ℕ, i<36 → t^wD0b i * e^wtjW0 i * σ i ∈ O)
    (ok : good0b n l m = true) : Reduces O (t^n * e^l * Pack.value σ m) 0 := by
  let d := cost63 wD0b m 36
  let q := cost63 wtjW0 m 36
  have whole : t^d * e^q * Pack.value σ m ∈ O := by
    have raw : ∏ k ∈ Finset.range 36,
        (t ^ wD0b k * e ^ wtjW0 k * σ k)^digit m k ∈ O := by
      apply O.prod_mem
      intro k hk
      exact O.pow_mem (slots k (Finset.mem_range.mp hk)) _
    simp only [mul_pow,← pow_mul,Finset.prod_mul_distrib,Finset.prod_pow_eq_pow_sum] at raw
    simp only [d,q,cost_sumx,Pack.value]
    exact raw
  have val : Reduces O (t^d * e^q * Pack.value σ m) _ := Reduces.self (⟨_,whole⟩ : O)
  change (Nat.ble d n && Nat.ble (d+q+1) (n+l)) = true at ok
  simp only [Bool.and_eq_true,Nat.ble_eq] at ok
  by_cases h : q < l
  · have a := ((st.pow (n-d)).mul (se.pow (l-q))).mul val
    rw [zero_pow (by omega : l-q ≠ 0),mul_zero,zero_mul,← mul_assoc,
      mul_mul_mul_comm,← pow_add,← pow_add,Nat.sub_add_cancel ok.1,Nat.sub_add_cancel h.le] at a
    exact a
  let b := q-l
  have bl : b+l=q := Nat.sub_add_cancel (by omega)
  have gap : n-d-b ≠ 0 := by omega
  have v : Reduces O (t/e) _ := Reduces.self (⟨_,bd⟩ : O)
  have a := ((st.pow (n-d-b)).mul (v.pow b)).mul val
  rw [zero_pow gap,zero_mul,zero_mul] at a
  have f : t^(n-d-b)*(t/e)^b*(t^d*e^q*Pack.value σ m) = t^n*e^l*Pack.value σ m := by
    rw [div_pow,← bl,pow_add]
    have p : t^(n-d-b)*t^b*t^d = t^n := by
      rw [← pow_add,← pow_add,show n-d-b+b+d=n by omega]
    rw [show t^(n-d-b)*(t^b/e^b)*(t^d*(e^b*e^l)*Pack.value σ m)=
      (t^(n-d-b)*t^b*t^d)*e^l*Pack.value σ m*(e^b/e^b) by ring,
      div_self (pow_ne_zero _ ne),mul_one,p]
  rwa [f] at a

theorem low_raw0b {p : Raw} (st : Reduces O t 0) (se : Reduces O e 0)
    (ne : e ≠ 0) (bd : t/e ∈ O)
    (slots : ∀ i : ℕ, i<36 → t^wD0b i * e^wtjW0 i * σ i ∈ O)
    (ok : inside0b n l p = true) :
    Reduces O (t^n * e^l * p.meaning σ) 0 := by
  induction p with
  | nil =>
    change Reduces O (_ * 0) 0
    rw [mul_zero]
    exact Reduces.zero O
  | node m u p ih =>
    obtain ⟨v,q⟩ := Bool.and_eq_true_iff.mp ok
    have z : Reduces O (u:F) (u:ResidueField O) :=
      ⟨(u:O),map_intCast O.subtype u,map_intCast _ _⟩
    have out := (z.mul (mono0b st se ne bd slots v)).add (ih q)
    rw [Raw.mn,mul_add,mul_left_comm _ (u:F)]
    rwa [mul_zero,zero_add] at out

end QSR.Integration.Ord.AxisField.Lower
