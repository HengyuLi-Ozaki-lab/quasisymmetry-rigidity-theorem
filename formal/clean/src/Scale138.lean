import Bounds138
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 900000000
set_option maxRecDepth 190000


variable {O : ValuationSubring K} {σ : ℕ → K} {s : K} {a d : ResidueField O}

theorem zero138
    (ra : Reduces O (σ 2) a) (na : a ≠ 0)
    (rd : Reduces O (σ 10) d) (nd : d ≠ 0)
    (p : Tiny134 O s (varP138.eval σ)) : Tiny134 O s (varZ138.eval σ) := by
  have aux : Tiny134 O s ((σ 10*σ 10 * (σ 2*σ 2))*varZ138.eval σ) := by
    convert p using 1
    simp only [varP138,varZ138,Form65.eval]
    ring
  exact aux.cancel ((rd.mul rd).mul (ra.mul ra)) (mul_ne_zero (mul_ne_zero nd nd) (mul_ne_zero na na))

theorem wipe138 (c : Base138 O σ) (z : Tiny134 O s (varZ138.eval σ)) :
    Tiny134 O s (varR138.eval σ) ∧ Tiny134 O s (varJ138.eval σ) := by
  letI : CharZero K := charZero_of_injective_algebraMap (algebraMap ℂ K).injective
  constructor
  · convert z.mul (O.mul_mem _ _ (O.mul_mem _ _ (c.mem 10) (c.mem 11)) (c.mem 2)) using 1
    simp only [varR138,varZ138,Form65.eval]
    ring
  · have aux : (σ 0*σ 2*σ 10*(((-448:ℤ):K)*σ 4+((128:ℤ):K)*σ 5)) ∈ O :=
      O.mul_mem _ _ (O.mul_mem _ _ (O.mul_mem _ _ (c.mem 0) (c.mem 2)) (c.mem 10))
        (O.add_mem _ _ (O.mul_mem _ _ (intCast_mem O.toSubring _) (c.mem 4))
          (O.mul_mem _ _ (intCast_mem O.toSubring _) (c.mem 5)))
    convert z.mul aux using 1
    simp only [varJ138,varZ138,Form65.eval]
    push_cast
    ring

theorem scale138 (S : Finset K) (h : ∃ x ∈ S, x ≠ 0) :
    ∃ s ∈ S, s ≠ 0 ∧ ∀ x ∈ S, x / s ∈ O := by
  classical
  induction S using Finset.induction_on with
  | empty => simp at h
  | @insert a T _ ih =>
    by_cases ex : ∃ x ∈ T, x ≠ 0
    · obtain ⟨s,ms,ns,dom⟩ := ih ex
      by_cases ok : a/s ∈ O
      · refine ⟨s,Finset.mem_insert_of_mem ms,ns,?_⟩
        intro x hx
        rcases Finset.mem_insert.mp hx with rfl | ht
        · exact ok
        · exact dom x ht
      have na : a ≠ 0 := by
        intro bad
        rw [bad,zero_div] at ok
        exact ok O.zero_mem
      have sa := (O.mem_or_inv_mem _).resolve_left ok
      rw [inv_div] at sa
      refine ⟨a,Finset.mem_insert_self _ _,na,?_⟩
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | ht
      · rw [div_self na]
        exact O.one_mem
      have aux := O.mul_mem _ _ (dom x ht) sa
      rwa [div_mul_div_cancel₀ ns] at aux
    · obtain ⟨s,ms,ns⟩ := h
      refine ⟨s,ms,ns,?_⟩
      have eq : s = a := (Finset.mem_insert.mp ms).resolve_right (fun h => ex ⟨s,h,ns⟩)
      subst a
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | ht
      · rw [div_self ns]
        exact O.one_mem
      have z : x = 0 := Classical.byContradiction (fun bad => ex ⟨x,ht,bad⟩)
      rw [z,zero_div]
      exact O.zero_mem

end QSR.Integration.Ord.AxisField.Lower
