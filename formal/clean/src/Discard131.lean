import Assembly130
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 6600000
set_option maxRecDepth 18000

/-- Drop all terms containing g⁵ or g⁴A. -/
noncomputable def keep131 : Raw → Raw :=
  @Raw.rec (fun _ => Raw) .nil
    (fun i u _ r => if 5 ≤ digit i 1 ∨ (4 ≤ digit i 1 ∧ 1 ≤ digit i 9) then r else Raw.node i u r)

private theorem discard_mono131 {O : ValuationSubring K} {σ : ℕ → K}
    (mem : ∀ j, σ j ∈ O) (sg : Reduces O (σ 1) 0) (sa : Reduces O (σ 9) 0)
    (ng : σ 1 ≠ 0) (i : ℕ)
    (drop : 5 ≤ digit i 1 ∨ (4 ≤ digit i 1 ∧ 1 ≤ digit i 9)) :
    Error130 O (σ 1) (Pack.value σ i) := by
  let R := ((Finset.range 36).erase 1).erase 9
  have go : 1 ∈ Finset.range 36 := by decide
  have ao : 9 ∈ (Finset.range 36).erase 1 := by decide
  have tail : ∏ j ∈ R, σ j ^ digit i j ∈ O := by
    apply O.prod_mem
    intro j _
    exact O.pow_mem (mem j) _
  unfold Pack.value
  rw [← Finset.mul_prod_erase _ _ go,← Finset.mul_prod_erase _ _ ao]
  rcases drop with hg | ⟨hg,ha⟩
  · obtain ⟨n,hn⟩ := Nat.exists_eq_add_of_le hg
    rw [hn,pow_add,pow_succ (σ 1) 4,mul_assoc]
    exact Error130.tail ng sg (O.mul_mem _ _ (O.pow_mem (mem 1) n)
      (O.mul_mem _ _ (O.pow_mem (mem 9) _) tail))
  · obtain ⟨n,hn⟩ := Nat.exists_eq_add_of_le hg
    obtain ⟨m,hm⟩ := Nat.exists_eq_add_of_le ha
    rw [hn,hm,pow_add,pow_add,pow_one,mul_assoc,mul_assoc (σ 9),
      mul_left_comm ((σ 1)^n) (σ 9),← mul_assoc ((σ 1)^4)]
    exact Error130.tail ng sa (O.mul_mem _ _ (O.pow_mem (mem 1) n)
      (O.mul_mem _ _ (O.pow_mem (mem 9) m) tail))

theorem keep_spec131 {O : ValuationSubring K} {σ : ℕ → K}
    (mem : ∀ j, σ j ∈ O) (sg : Reduces O (σ 1) 0) (sa : Reduces O (σ 9) 0) (p : Raw) :
    Error130 O (σ 1) (p.meaning σ - (keep131 p).meaning σ) := by
  by_cases ng : σ 1 = 0
  · unfold Error130
    rw [ng,zero_pow (by decide : 4 ≠ 0),div_zero]
    exact Reduces.zero O
  induction p with
  | nil =>
    change Error130 O (σ 1) (0-0)
    unfold Error130
    rw [sub_self,zero_div]
    exact Reduces.zero O
  | node i u p ih =>
    change Error130 O (σ 1) ((Raw.node i u p).meaning σ -
      (if 5 ≤ digit i 1 ∨ (4 ≤ digit i 1 ∧ 1 ≤ digit i 9) then keep131 p
        else Raw.node i u (keep131 p)).meaning σ)
    split
    · next drop =>
      rw [Raw.mn,add_sub_assoc]
      exact ((discard_mono131 mem sg sa ng i drop).mul (intCast_mem O.toSubring u)).add ih
    · rw [Raw.mn,Raw.mn,add_sub_add_left_eq_sub]
      exact ih

end QSR.Integration.Ord.AxisField.Lower
