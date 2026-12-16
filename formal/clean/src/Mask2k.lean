import JointCases150
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 95000000
set_option maxRecDepth 110000
attribute [local instance] czW1f

variable {O : ValuationSubring K} {σ : ℕ → K}

theorem Side138.mono2k (c : Side138 O σ) (e : σ 13=σ 9) {i : ℕ}
    (h : mask138 2 0 i = true) : Pack.value σ i / σ 9^3 ∈ O := by
  let R := ((Finset.range 36).erase 9).erase 13
  have go : 9 ∈ Finset.range 36 := by decide
  have zo : 13 ∈ (Finset.range 36).erase 9 := by decide
  have hr : ∏ j ∈ R, σ j ^ digit i j ∈ O :=
    O.prod_mem (fun j _ => O.pow_mem (c.mem j) _)
  obtain ⟨hn,hm,hp⟩ := of_decide_eq_true h
  obtain ⟨u,hu⟩ := Nat.exists_eq_add_of_le (show 3≤digit i 9 + digit i 13 by omega)
  unfold Pack.value
  rw [← Finset.mul_prod_erase _ _ go,← Finset.mul_prod_erase _ _ zo,
    e,←mul_assoc,←pow_add,hu,pow_add,mul_assoc,mul_div_cancel_left₀ _ (pow_ne_zero _ c.ng)]
  exact O.toSubring.mul_mem (O.pow_mem (c.mem 9) _) hr

theorem Side138.discard2k (c : Side138 O σ) (e : σ 13=σ 9) (p : Raw) :
    (p.meaning σ-(keep138 2 0 p).meaning σ)/σ 9^3 ∈ O := by
  induction p with
  | nil =>
    change ((0:K)-0)/σ 9^3 ∈ O
    rw [sub_self,zero_div]
    exact O.zero_mem
  | node i u p ih =>
    change ((Raw.node i u p).meaning σ -
      (if mask138 2 0 i then keep138 2 0 p else Raw.node i u (keep138 2 0 p)).meaning σ)/σ 9^3 ∈ O
    split
    · next drop =>
      rw [Raw.mn,add_sub_assoc,add_div,mul_div_assoc]
      exact O.toSubring.add_mem (O.toSubring.mul_mem (intCast_mem _ u) (c.mono2k e drop)) ih
    · rw [Raw.mn,Raw.mn,add_sub_add_left_eq_sub]
      exact ih

theorem Side138.strong2k (c : Side138 O σ) (e : σ 13=σ 9) {p : Form65}
    (test : check138 2 0 p = true) : p.eval σ/σ 9^3 ∈ O := by
  obtain ⟨ok,empty⟩ := Bool.and_eq_true_iff.mp test
  have hp : imag131 (keep138 2 0 p.code.p) = .nil := by
    cases h : imag131 (keep138 2 0 p.code.p) with
    | nil => rfl
    | node => rw [h] at empty; exact False.elim (Bool.false_ne_true empty)
  have eq := imag_spec131 c.sq (keep138 2 0 p.code.p)
  rw [hp] at eq
  have raw := c.discard2k e p.code.p
  rw [← eq,form_code131 σ p ok] at raw
  change (p.eval σ - 0)/σ 9^3 ∈ O at raw
  rwa [sub_zero] at raw

theorem strip2k {η q l c : K} (ne : η ≠ 0)
    (t : q/η^3∈O) (u : (q-η*(l+η*c))/η^3∈O) :
    (l+η*c)/η^2∈O := by
  have v := O.toSubring.sub_mem t u
  rw [←sub_div,sub_sub_cancel,pow_succ',mul_div_mul_left _ _ ne] at v
  exact v
end QSR.Integration.Ord.AxisField.Lower
