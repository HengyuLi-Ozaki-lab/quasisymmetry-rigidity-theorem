import Assembly62
noncomputable section
namespace QSR.Integration.Ord.AxisField.Fast
open QSR.Target QSR.LocalJet Third IsLocalRing Lower Lower.Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 3000000
set_option maxRecDepth 9000

/-! The only extra slots are the actual seventh derivatives. -/
noncomputable def order63 (l i : ℕ) : ℕ :=
  if i=34 ∨ i=35 then 7 else order56 l i
noncomputable def level63 (l i : ℕ) : ℕ := order63 l i - 1
noncomputable def extra63 (l i : ℕ) : ℕ := level63 l i / 2

noncomputable def cost63 (w : ℕ → ℕ) (m : ℕ) : ℕ → ℕ :=
  Nat.rec 0 (fun i a => a + w i * digit m i)

noncomputable def fits63 (l n b t m : ℕ) : Bool :=
  Nat.ble (cost63 (order63 l) m 36) n &&
  Nat.ble (cost63 (level63 l) m 36) b &&
  Nat.ble (cost63 (extra63 l) m 36) t

noncomputable def inside63 (l n b t : ℕ) : Raw → Bool :=
  @Raw.rec (fun _ => Bool) true (fun i _ _ r => fits63 l n b t i && r)

noncomputable def small63 (l n b t : ℕ) (x : Pack.Data) : Bool := x.ok && inside63 l n b t x.p

theorem cost_sumx (w : ℕ → ℕ) (m n : ℕ) :
    cost63 w m n = ∑ i ∈ Finset.range n, w i * digit m i := by
  induction n with
  | zero => simp [cost63]
  | succ n ih =>
    rw [Finset.sum_range_succ, ← ih]
    rfl

variable {F : Type} [Field F] {O : ValuationSubring F}
  {ε : F} {e ω : O} {σ : ℕ → F} {l n b t : ℕ}

def Sized63 (O : ValuationSubring F) (ε : F) (e ω : O) (σ : ℕ → F) (l n : ℕ) : Prop :=
  ∀ i : ℕ, i < 36 → order63 l i ≤ n →
    ε ^ order63 l i * (e:F) ^ level63 l i * (ω:F) ^ extra63 l i * σ i ∈ O

theorem increase56x {x y : F} {a b : ℕ} (hx : x ∈ O) (le : a ≤ b)
    (h : x^a * y ∈ O) : x^b * y ∈ O := by
  obtain ⟨c,rfl⟩ := Nat.exists_eq_add_of_le le
  rw [add_comm,pow_add,mul_assoc]
  exact O.toSubring.mul_mem (O.pow_mem hx c) h

theorem bound_monomialx (he : ε ∈ O) (seed : Sized63 O ε e ω σ l n)
    {m : ℕ} (ok : fits63 l n b t m = true) :
    ε^n * (e:F)^b * (ω:F)^t * Pack.value σ m ∈ O := by
  simp only [fits63,Bool.and_eq_true_iff,Nat.ble_eq,cost_sumx] at ok
  obtain ⟨⟨hn,hb⟩,ht⟩ := ok
  have product : ∏ i ∈ Finset.range 36,
      (ε ^ order63 l i * (e:F) ^ level63 l i * (ω:F) ^ extra63 l i * σ i)^digit m i ∈ O := by
    apply O.prod_mem
    intro i hi
    by_cases hz : digit m i = 0
    · rw [hz,pow_zero]; exact O.one_mem
    have le : order63 l i * digit m i ≤ n :=
      (Finset.single_le_sum (f := fun j => order63 l j * digit m j)
        (fun _ _ => Nat.zero_le _) hi).trans hn
    exact O.pow_mem (seed i (Finset.mem_range.mp hi)
      ((Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero hz)).trans le)) _
  simp only [mul_pow,← pow_mul,Finset.prod_mul_distrib,Finset.prod_pow_eq_pow_sum] at product
  obtain ⟨f,hf⟩ := Nat.exists_eq_add_of_le hn
  obtain ⟨g,hg⟩ := Nat.exists_eq_add_of_le hb
  obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le ht
  rw [hf,hg,hj,pow_add,pow_add,pow_add]
  have q := O.toSubring.mul_mem (O.toSubring.mul_mem (O.pow_mem he f) (O.pow_mem e.property g))
    (O.pow_mem ω.property j)
  unfold Pack.value
  convert O.toSubring.mul_mem q product using 1
  ring


theorem inside_memx (he : ε ∈ O) (seed : Sized63 O ε e ω σ l n)
    {p : Raw} (ok : inside63 l n b t p = true) :
    ε^n * (e:F)^b * (ω:F)^t * p.meaning σ ∈ O := by
  induction p with
  | nil =>
    change _ * (0:F) ∈ _
    rw [mul_zero]
    exact O.zero_mem
  | node m u p ih =>
    obtain ⟨v,q⟩ := Bool.and_eq_true_iff.mp ok
    rw [Raw.mn,mul_add,mul_left_comm _ (u:F)]
    exact O.toSubring.add_mem (O.toSubring.mul_mem (show (u:F) ∈ O from by
      rw [← map_intCast O.subtype u]; exact (u:O).property)
      (bound_monomialx he seed v)) (ih q)

theorem check_smallx [Algebra ℂ F] (lo : ConstantsIn O) (he : Reduces O ε 0)
    (seed : Sized63 O ε e ω σ l n) {u : ResidueField O}
    (unit : Reduces O (Pack.basis σ) u) (nu : u ≠ 0)
    {x : F} {p : Pack.Data} (val : Pack.Correct σ x p)
    (test : small63 l n b t p = true) :
    Reduces O (ε^(n+1) * (e:F)^b * (ω:F)^t * x) 0 := by
  letI : CharZero (ResidueField O) := lo.characteristic
  obtain ⟨ok,v⟩ := Bool.and_eq_true_iff.mp test
  obtain ⟨ns,_,eq⟩ := val ok
  have mem := inside_memx (as_member he) seed v
  have nat : Reduces O (p.s:F) (p.s:ResidueField O) := by
    simpa only [map_natCast] using lo.specialize (p.s:ℂ)
  have den := nat.mul (unit.pow p.d)
  have nz : (p.s:ResidueField O) * u^p.d ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.mpr ns) (pow_ne_zero _ nu)
  let y : O := ⟨_,mem⟩
  have out := he.mul ((Reduces.self y).div den nz)
  rw [zero_mul] at out
  convert out using 1
  dsimp only [y]
  rw [eq,pow_succ]
  have q := den.nonzero nz
  rw [show ε^n * (e:F)^b * (ω:F)^t * (x * (p.s:F) * Pack.basis σ ^ p.d) =
      (ε^n * (e:F)^b * (ω:F)^t * x) * ((p.s:F) * Pack.basis σ ^ p.d) by ring,
      mul_div_cancel_right₀ _ q]
  ring

end QSR.Integration.Ord.AxisField.Fast
