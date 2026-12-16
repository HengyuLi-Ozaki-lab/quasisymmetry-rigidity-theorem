import PowerW4g
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 1600000000
set_option maxRecDepth 230000

namespace Drift4d

variable {O : ValuationSubring K} {M : IntermediateField ℂ K} {s x y A r : K}

theorem RankOne.dominate (h : RankOne O M A) (ms : s ∈ M) (ss : Reduces O s 0)
    (my : y ∈ M) (ny : y ≠ 0) : ∃ N : ℕ, s^N/y ∈ O := by
  by_cases ns : s=0
  · refine ⟨1,?_⟩
    rw [ns,pow_one,zero_div]
    exact O.zero_mem
  by_cases inv : y⁻¹ ∈ O
  · refine ⟨0,?_⟩
    rwa [pow_zero,one_div]
  have oy := (O.mem_or_inv_mem y).resolve_right inv
  have ry : Reduces O y 0 := by
    have e := Reduces.self (⟨_,oy⟩ : O)
    by_cases k : residue O ⟨_,oy⟩ = 0
    · rw [k] at e
      exact e
    exact (inv (as_member (e.inv k))).elim
  obtain ⟨n,m,_,nm,u⟩ := (h _ ms ns ss).chain (h _ my ny ry)
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero nm
  have b := O.mul_mem _ _ u.mem (O.pow_mem oy k)
  rw [pow_succ',div_mul_eq_div_div,div_mul_cancel₀ _ (pow_ne_zero _ ny)] at b
  exact ⟨n,b⟩

noncomputable def Cutoff (O : ValuationSubring K) (M : IntermediateField ℂ K) (r : K) :=
  ∀ s ∈ M, Reduces O s 0 → ∀ y ∈ M, y ≠ 0 →
    ∃ N : ℕ, ∀ n ≥ N, ∀ x ∈ M, x ∈ O → ∀ j : ℕ, Tiny134 O y ((D r)^[j] (s^n*x))

theorem cutoff (clock : Transport4c.Clock O M r) (h : RankOne O M A) : Cutoff O M r := by
  intro s ms ss y my ny
  obtain ⟨k,b⟩ := h.dominate ms ss my ny
  refine ⟨k+1,?_⟩
  intro n hn x mx ox j
  have a : Tiny134 O y (s^n*x) := by
    have m := O.mul_mem _ _ (O.pow_mem (as_member ss) (n-(k+1))) ox
    have t := (smallW4a ss b).mul m
    convert t using 1
    rw [show n=(n-(k+1))+(k+1) from (Nat.sub_add_cancel hn).symm,pow_add,pow_succ',
      Nat.add_sub_cancel]
    ring
  have p (l : ℕ) : (D r)^[l] (s^n*x) ∈ M := by
    induction l with
    | zero => exact mul_mem (pow_mem ms _) mx
    | succ l ih =>
      rw [Function.iterate_succ_apply']
      exact mul_mem clock.mr (clock.closed _ ih)
  induction j with
  | zero => exact a
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    exact clock.small _ (p j) _ ih

end Drift4d
end QSR.Integration.Ord.AxisField.Lower

