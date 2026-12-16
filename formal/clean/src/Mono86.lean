import Cost86
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 6500000
set_option maxRecDepth 12000

variable {F : Type} [Field F] {R : ValuationSubring F} {t β τ σ : F}
    {v : ℕ → F} {l j n m b d : ℕ}

def Cap86 (R : ValuationSubring F) (t β τ σ : F) (v : ℕ → F) : Prop :=
  ∀ i : ℕ, i<36 → speed77 i ≤ 5 →
    t^wt77 i * β^exp86 i * τ^speed77 i * v i / σ^band84 2 i ∈ R

theorem product86 (slots : Cap86 R t β τ σ v) (le : cost63 speed77 m 36 ≤ 5) :
    t^(cost63 wt77 m 36) * β^(cost63 exp86 m 36) * τ^(cost63 speed77 m 36) *
      Pack.value v m / σ^(cost63 (band84 2) m 36) ∈ R := by
  have raw : ∏ i ∈ Finset.range 36,
      (t^wt77 i * β^exp86 i * τ^speed77 i * v i / σ^band84 2 i)^digit m i ∈ R := by
    apply R.prod_mem
    intro i hi
    by_cases q : digit m i = 0
    · rw [q,pow_zero];exact R.one_mem
    have e : speed77 i * digit m i ≤ cost63 speed77 m 36 := by
      rw [cost_sumx]
      exact Finset.single_le_sum (f:=fun i => speed77 i * digit m i) (fun _ _ => Nat.zero_le _) hi
    have lim : speed77 i ≤ 5 := (Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero q)).trans (e.trans le)
    exact R.pow_mem (slots i (Finset.mem_range.mp hi) lim) _
  simp only [div_pow,mul_pow,← pow_mul,Finset.prod_div_distrib,Finset.prod_mul_distrib,
      Finset.prod_pow_eq_pow_sum] at raw
  simp only [cost_sumx,Pack.value]
  exact raw

theorem squeeze86 {x : F} (ns : σ ≠ 0) (ms : σ ∈ R)
    (sm : Reduces R x 0) (bnd : x/σ ∈ R)
    {u z : ℕ} (pu : 1≤u) (pz : 2≤u+z) :
    Reduces R (σ^(u+z-1)*(x/σ)^u) 0 := by
  have q := (Reduces.self (⟨_,R.pow_mem ms (u+z-2)⟩ : R)).mul
    (sm.mul (Reduces.self (⟨_,R.pow_mem bnd (u-1)⟩ : R)))
  change Reduces R (σ^(u+z-2)*(x*(x/σ)^(u-1))) _ at q
  rw [zero_mul,mul_zero] at q
  rw [show σ^(u+z-1) = σ^(u+z-2)*σ by rw [← pow_succ];congr 1;omega,
    show (x/σ)^u = (x/σ)*(x/σ)^(u-1) by rw [← pow_succ',Nat.sub_add_cancel pu],
    mul_assoc,← mul_assoc σ,mul_div_cancel₀ _ ns]
  exact q

theorem mono86 (st : Reduces R t 0) (nt : t ≠ 0) (sb : Reduces R β 0) (nb : β ≠ 0)
    (ns : σ ≠ 0) (ms : σ ∈ R) (sm : Reduces R (τ/(t^2*β)) 0)
    (bd : τ/(t^2*β)/σ ∈ R) (slots : Cap86 R t β τ σ v)
    (cap : Good b m) (lim : 36*6*b<65536) (hj : j≤5)
    (ok : weight86 n j d m = true) :
    Reduces R (t^(2*n+d) * β^n * τ^j * Pack.value v m / σ) 0 := by
  have ce : ∀ i, i<36 → exp86 i ≤ 6 := by intro i _;unfold exp86 tag84;split_ifs <;> decide
  have cz : ∀ i, i<36 → band84 2 i ≤ 6 := by intro i _;unfold band84;split <;> decide
  let a := cost63 wt77 m 36
  let B := cost63 exp86 m 36
  let c := cost63 speed77 m 36
  let z := cost63 (band84 2) m 36
  let u := j-c
  let i := 2*n+d+2*u-a
  let k := n+u-B
  unfold weight86 at ok
  rw [dot_eq85 cap lim cap_wt85,dot_eq85 cap lim ce,dot_eq85 cap lim cap_speed85,
    dot_eq85 cap lim cz] at ok
  change (Nat.ble c j && Nat.ble a (2*n+2*u+d) && Nat.ble B (n+u) && Nat.ble 1 (u+z) &&
    (Nat.ble (a+1) (2*n+2*u+d) || Nat.ble (B+1) (n+u) || (Nat.ble 1 u && Nat.ble 2 (u+z)))) = true at ok
  simp only [Bool.and_eq_true,Bool.or_eq_true,Nat.ble_eq] at ok
  obtain ⟨⟨⟨⟨hc,ha⟩,hb⟩,hz⟩,gap⟩ := ok
  have tp : t^i*t^a = t^(2*n+d)*(t^2)^u := by
    rw [← pow_mul,← pow_add,← pow_add,show i+a = 2*n+d+2*u by unfold i;omega]
  have bp : β^k*β^B = β^n*β^u := by
    rw [← pow_add,← pow_add,show k+B = n+u by unfold k;omega]
  have ep : τ^u*τ^c = τ^j := by rw [← pow_add, Nat.sub_add_cancel hc]
  have sp : σ^(u+z-1)/(σ^u*σ^z) = 1/σ := by
    rw [← pow_add, div_eq_div_iff (pow_ne_zero _ ns) ns,one_mul,← pow_succ,Nat.sub_add_cancel hz]
  have fact : t^(2*n+d) * β^n * τ^j * Pack.value v m / σ =
      (t^i * β^k) * (σ^(u+z-1) * (τ/(t^2*β)/σ)^u) *
      (t^a*β^B*τ^c*Pack.value v m / σ^z) := by
    rw [div_pow,div_pow, show t^i * β^k * (σ^(u+z-1)*(τ^u / (t^2*β)^u / σ^u)) *
      (t^a*β^B*τ^c*Pack.value v m / σ^z) =
      ((t^i*t^a)*(β^k*β^B)/(t^2*β)^u) * (τ^u*τ^c) * Pack.value v m *
        (σ^(u+z-1)/(σ^u*σ^z)) by ring,
      tp,bp,ep,sp,show t^(2*n+d)*(t^2)^u*(β^n*β^u) = t^(2*n+d)*β^n*(t^2*β)^u by rw [mul_pow];ring,
      mul_div_cancel_right₀ _ (pow_ne_zero _ (mul_ne_zero (pow_ne_zero _ nt) nb))]
    ring
  rw [fact]
  have whole := Reduces.self (⟨_,product86 slots (hc.trans hj)⟩ : R)
  have p := (st.pow i).mul (sb.pow k)
  have mid := (Reduces.self (⟨_,R.pow_mem ms (u+z-1)⟩ : R)).mul
    (Reduces.self (⟨_,R.pow_mem bd u⟩ : R))
  have out := (p.mul mid).mul whole
  rcases gap with (e|e)|⟨pu,pz⟩
  · rw [zero_pow (by unfold i;omega : i ≠ 0),zero_mul,zero_mul,zero_mul] at out
    exact out
  · rw [zero_pow (by unfold k;omega : k ≠ 0),mul_zero,zero_mul,zero_mul] at out
    exact out
  · have q := (p.mul (squeeze86 ns ms sm bd pu pz)).mul whole
    rw [mul_zero,zero_mul] at q
    exact q

end QSR.Integration.Ord.AxisField.Lower
