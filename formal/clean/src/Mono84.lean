import Cost84
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 6500000
set_option maxRecDepth 12000

variable {F : Type} [Field F] {O : ValuationSubring F} {t β τ γ : F}
    {v : ℕ → F} {l j D n m : ℕ}

def Cap84 (O : ValuationSubring F) (l j : ℕ) (t β τ γ : F) (v : ℕ → F) : Prop :=
  ∀ i : ℕ, i<36 → speed77 i ≤ l+1 →
    let x := t^wt77 i * β^tag84 i * τ^speed77 i * γ^band84 l i * v i
    x ∈ O ∧ (tiny84 l j i = true → Reduces O x 0)

theorem marked_product84 (slots : Cap84 O l j t β τ γ v) (safe : safe84 l m = true) :
    let z := t^(cost63 wt77 m 36) * β^(cost63 tag84 m 36) * τ^(cost63 speed77 m 36) *
      γ^(cost63 (band84 l) m 36) * Pack.value v m
    z ∈ O ∧ (marked84 l j m = true → Reduces O z 0) := by
  intro z
  let a (i : ℕ) := (t^wt77 i * β^tag84 i * τ^speed77 i * γ^band84 l i * v i)^digit m i
  simp only [safe84,List.all_eq_true,List.mem_range,Bool.or_eq_true,Nat.ble_eq] at safe
  have prod {s : Finset ℕ} (le : s ⊆ Finset.range 36) : ∏ i ∈ s, a i ∈ O := by
    apply O.prod_mem
    intro i hi
    have good := Finset.mem_range.mp (le hi)
    rcases safe i good with ok|absent
    · exact O.pow_mem (slots i good ok).1 _
    · unfold a
      rw [show digit m i = 0 by omega,pow_zero]
      exact O.one_mem
  have eq : z = ∏ i ∈ Finset.range 36, a i := by
    simp only [z,a,cost_sumx,Pack.value,mul_pow,← pow_mul,
      Finset.prod_mul_distrib,Finset.prod_pow_eq_pow_sum]
  rw [eq]
  refine ⟨prod (Finset.Subset.refl _),?_⟩
  intro flag
  simp only [marked84,List.any_eq_true,List.mem_range,Bool.and_eq_true,Nat.ble_eq] at flag
  obtain ⟨i,hi,mark,pos⟩ := flag
  have sm : Reduces O (a i) 0 := by
    simpa only [zero_pow (by omega : digit m i ≠ 0)] using
      ((slots i hi ((safe i hi).resolve_right (by omega))).2 mark).pow (digit m i)
  have rest := prod (Finset.erase_subset i (Finset.range 36))
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_range.mpr hi)]
  have val := sm.mul (Reduces.self (⟨_,rest⟩ : O))
  rw [zero_mul] at val
  exact val

theorem mono84 (st : Reduces O t 0) (nt : t ≠ 0)
    (sb : Reduces O β 0) (nb : β ≠ 0) (sg : Reduces O γ 0)
    (bounded : τ/(t^2*β) ∈ O) (slots : Cap84 O l j t β τ γ v)
    (ok : cost84 l j D n m = true) :
    Reduces O (t^n * β^2 * τ^j * γ^D * Pack.value v m) 0 := by
  let a := cost63 wt77 m 36
  let b := cost63 tag84 m 36
  let c := cost63 speed77 m 36
  let z := cost63 (band84 l) m 36
  let u := j-c
  let i := n+2*u-a
  let k := 2+u-b
  change (Nat.ble c j && Nat.ble (a+2*c) (n+2*j) && Nat.ble (b+c) (2+j) && Nat.ble z D &&
    safe84 l m && (Nat.ble (a+2*c+1) (n+2*j) || Nat.ble (b+c+1) (2+j) ||
      Nat.ble (z+1) D || marked84 l j m)) = true at ok
  simp only [Bool.and_eq_true,Bool.or_eq_true,Nat.ble_eq] at ok
  obtain ⟨⟨⟨⟨⟨hc,ha⟩,hb⟩,hz⟩,safe⟩,gap⟩ := ok
  have tp : t^i*t^a = t^n*(t^2)^u := by
    rw [← pow_mul,← pow_add,← pow_add,show i+a = n+2*u by unfold i u;omega]
  have bp : β^k*β^b = β^2*β^u := by
    rw [← pow_add,← pow_add,show k+b = 2+u by unfold k u;omega]
  have ep : τ^u*τ^c = τ^j := by rw [← pow_add, Nat.sub_add_cancel hc]
  have fact : t^n * β^2 * τ^j * γ^D * Pack.value v m =
      (t^i * β^k * γ^(D-z) * (τ/(t^2*β))^u) * (t^a*β^b*τ^c*γ^z*Pack.value v m) := by
    rw [div_pow, show t^i * β^k * γ^(D-z) * (τ^u / (t^2*β)^u) * (t^a*β^b*τ^c*γ^z*Pack.value v m) =
      ((t^i*t^a)*(β^k*β^b)/(t^2*β)^u) * (τ^u*τ^c) * (γ^(D-z)*γ^z) * Pack.value v m by ring,
      tp,bp,ep,← pow_add γ,Nat.sub_add_cancel hz,
      show t^n*(t^2)^u*(β^2*β^u) = t^n*β^2*(t^2*β)^u by rw [mul_pow];ring,
      mul_div_cancel_right₀ _ (pow_ne_zero _ (mul_ne_zero (pow_ne_zero _ nt) nb))]
  rw [fact]
  obtain ⟨whole,marked⟩ := marked_product84 slots safe
  have pref := (((st.pow i).mul (sb.pow k)).mul (sg.pow (D-z))).mul
    (Reduces.self (⟨_,O.pow_mem bounded u⟩ : O))
  have out := pref.mul (Reduces.self (⟨_,whole⟩ : O))
  rcases gap with ((e|e)|e)|flag
  · rw [zero_pow (by unfold i u;omega : i ≠ 0),zero_mul,zero_mul,zero_mul,zero_mul] at out
    exact out
  · rw [zero_pow (by unfold k u;omega : k ≠ 0),mul_zero,zero_mul,zero_mul,zero_mul] at out
    exact out
  · rw [zero_pow (by omega : D-z ≠ 0),mul_zero,zero_mul,zero_mul] at out
    exact out
  · have val := pref.mul (marked flag)
    rw [mul_zero] at val
    exact val

end QSR.Integration.Ord.AxisField.Lower
