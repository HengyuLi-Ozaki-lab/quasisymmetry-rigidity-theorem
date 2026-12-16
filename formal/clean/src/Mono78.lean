import Cost78
/-! Factor the three scaling parameters before reducing the monomial.
The proof divides only by t and ε, never by η or a residue. -/
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 5000000
set_option maxRecDepth 12000

variable {F : Type} [Field F] {O : ValuationSubring F} {t ε η : F}
    {σ : ℕ → F} {n l j m : ℕ}

theorem mono78 (st : Reduces O t 0) (nt : t ≠ 0) (ne : ε ≠ 0)
    (bd : ε/t^2 ∈ O) (su : Reduces O (η/ε) 0)
    (slots : ∀ i : ℕ, i < 36 → t ^ wt68 i * ε ^ count78 i * η ^ speed77 i * σ i ∈ O)
    (ok : cost78 n l j m = true) :
    Reduces O (t^n * ε^l * η^j * Pack.value σ m) 0 := by
  let a := cost63 wt68 m 36
  let b := cost63 count78 m 36
  let c := cost63 speed77 m 36
  let i := n+2*(l+j) - (a+2*(b+c))
  let h := l+j-(b+c)
  let p := j-c
  have whole : t^a * ε^b * η^c * Pack.value σ m ∈ O := by
    have r : ∏ k ∈ Finset.range 36,
        (t ^ wt68 k * ε ^ count78 k * η ^ speed77 k * σ k)^digit m k ∈ O := by
      apply O.prod_mem
      intro k hk
      exact O.pow_mem (slots k (Finset.mem_range.mp hk)) _
    simp only [mul_pow,← pow_mul,Finset.prod_mul_distrib,Finset.prod_pow_eq_pow_sum] at r
    simp only [a,b,c,cost_sumx,Pack.value]
    exact r
  change (Nat.ble c j && Nat.ble (b+c) (l+j) && Nat.ble (a+2*(b+c)) (n+2*(l+j)) &&
    (Nat.ble (c+1) j || Nat.ble (a+2*(b+c)+1) (n+2*(l+j)))) = true at ok
  simp only [Bool.and_eq_true,Bool.or_eq_true,Nat.ble_eq] at ok
  obtain ⟨⟨⟨hc,hl⟩,ha⟩,gap⟩ := ok
  have tp : t^i*t^a = t^n*(t^2)^h := by
    rw [← pow_mul,← pow_add,← pow_add,show i+a = n+2*h by unfold i h; omega]
  have ep : ε^h*ε^b = ε^l*ε^p := by
    rw [← pow_add,← pow_add,show h+b = l+p by unfold h p; omega]
  have up : η^p*η^c = η^j := by rw [← pow_add,Nat.sub_add_cancel hc]
  have fact : t^n * ε^l * η^j * Pack.value σ m =
      (t^i * (ε/t^2)^h * (η/ε)^p) * (t^a * ε^b * η^c * Pack.value σ m) := by
    rw [div_pow,div_pow,show t^i * (ε^h/(t^2)^h) * (η^p/ε^p) *
      (t^a * ε^b * η^c * Pack.value σ m) =
      ((t^i*t^a)/(t^2)^h) * ((ε^h*ε^b)/ε^p) * (η^p*η^c) * Pack.value σ m by ring,
      tp,ep,up,mul_div_cancel_right₀ _ (pow_ne_zero _ (pow_ne_zero _ nt)),
      mul_div_cancel_right₀ _ (pow_ne_zero _ ne)]
  rw [fact]
  have pref := ((st.pow i).mul (Reduces.self (⟨_,O.pow_mem bd h⟩ : O))).mul (su.pow p)
  have out := pref.mul (Reduces.self (⟨_,whole⟩ : O))
  rcases gap with jgap|tgap
  · rw [zero_pow (by unfold p; omega : p ≠ 0),mul_zero,zero_mul] at out
    exact out
  · rw [zero_pow (by unfold i; omega : i ≠ 0),zero_mul,zero_mul,zero_mul] at out
    exact out

end QSR.Integration.Ord.AxisField.Lower
