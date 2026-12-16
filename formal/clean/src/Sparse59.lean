import Power59
noncomputable section
namespace QSR.Integration.Ord.AxisField.Fast
open QSR.Target QSR.LocalJet Third IsLocalRing Lower Lower.Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 3600000
set_option maxRecDepth 9000

variable {O : ValuationSubring K} {ε : K} {e : O} {m n b s t : ℕ} {x y : K}

noncomputable def degree59 (l i : ℕ) : ℕ :=
  if i=23 then 1 else order56 l i

noncomputable def pass59 (l n b : ℕ) : Raw → Bool :=
  @Raw.rec (fun _ => Bool) true (fun i _ _ q =>
    Nat.ble (cost56 (degree59 l) i 36) n &&
    Nat.ble (cost56 (level56 l) i 36) b && q)

noncomputable def check59 (l n b : ℕ) (d : Pack.Data) : Bool :=
  d.ok && pass59 l n b d.p

def Basis59 (O : ValuationSubring K) (ε : K) (e : O) (σ : ℕ → K) (l m : ℕ) : Prop :=
  ∀ i : ℕ, i < 36 → degree59 l i < 99 →
    Band O ε e m (degree59 l i) (level56 l i) (σ i)

variable {σ : ℕ → K} {l : ℕ}
theorem single_band (lo : ConstantsIn O) (he : ε ∈ O) (base : Basis59 O ε e σ l m)
    {j : ℕ} (hn : cost56 (degree59 l) j 36 ≤ n)
    (hb : cost56 (level56 l) j 36 ≤ b) (lim : n < 99) :
    Band O ε e m n b (Pack.value σ j) := by
  rw [cost_sum] at hn hb
  have one (i : ℕ) (hi : i ∈ Finset.range 36) :
      Band O ε e m (degree59 l i * digit j i) (level56 l i * digit j i)
        (σ i ^ digit j i) := by
    by_cases h : digit j i = 0
    · rw [h,Nat.mul_zero,Nat.mul_zero,pow_zero]
      exact Band.one _ _ _ _ lo
    have v : degree59 l i * digit j i ≤ n :=
      (Finset.single_le_sum (f := fun t => degree59 l t * digit j t)
        (fun _ _ => Nat.zero_le _) hi).trans hn
    exact (base i (Finset.mem_range.mp hi)
      (lt_of_le_of_lt ((Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero h)).trans v) lim)).pow lo _
  have product (S : Finset ℕ) (sub : S ⊆ Finset.range 36) :
      Band O ε e m (∑ i ∈ S,degree59 l i * digit j i)
        (∑ i ∈ S,level56 l i * digit j i) (∏ i ∈ S,σ i ^ digit j i) := by
    induction S using Finset.induction_on with
    | empty =>
      rw [Finset.sum_empty,Finset.sum_empty,Finset.prod_empty]
      exact Band.one _ _ _ _ lo
    | @insert i S h ih =>
      rw [Finset.sum_insert h,Finset.sum_insert h,Finset.prod_insert h]
      exact (one i (sub (Finset.mem_insert_self i S))).mul
        (ih (fun a u => sub (Finset.mem_insert_of_mem u)))
  exact (product _ (Finset.Subset.refl _)).raise he hn hb

theorem raw_band (lo : ConstantsIn O) (he : ε ∈ O) (base : Basis59 O ε e σ l m)
    {p : Raw} (ok : pass59 l n b p = true) (lim : n < 99) :
    Band O ε e m n b (p.meaning σ) := by
  induction p with
  | nil => exact Band.zero _ _ _ _ _ _
  | node j u p ih =>
    change (Nat.ble (cost56 (degree59 l) j 36) n && Nat.ble (cost56 (level56 l) j 36) b && pass59 l n b p) = true at ok
    simp only [Bool.and_eq_true_iff,Nat.ble_eq] at ok
    have a : Band O ε e m 0 0 (u:K) := by
      simpa only [map_intCast] using Band.scalar O ε e m lo (u:ℂ)
    rw [Raw.mn]
    have y := a.mul (single_band lo he base ok.1.1 ok.1.2 lim)
    rw [Nat.zero_add,Nat.zero_add] at y
    exact y.add (ih ok.2)

end QSR.Integration.Ord.AxisField.Fast
