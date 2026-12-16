import Defs0as
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.Normal0as
open IsLocalRing
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 50000000
set_option maxRecDepth 90000
variable {F : Type} [_root_.Field F] [Algebra ℂ F]
variable {I : IntermediateField ℂ F} {O : ValuationSubring F} {D : Derivation ℂ F F}
variable {s x y z : F} {j : ℕ} {a b c d q : ResidueField O}

theorem step {E : Type} [_root_.Field E] [CharZero E]
    (n : ℕ) {r : E} (lo : PosIW1i (1+r)) (hi : PosIW1i (-r)) :
    PosIW1i (r+(↑(n+1):E)) ∧ ∀ k : ℕ, r+(↑(n+1):E) ≠ (k:E) := by
  obtain ⟨u,hu,eu⟩ := lo
  obtain ⟨v,hv,ev⟩ := hi
  have same : u+v=1 := by
    apply Rat.cast_injective (α:=E)
    push_cast
    rw [← eu,← ev]
    ring
  have e : r+(↑(n+1):E) = ((u+n:ℚ):E) := by
    push_cast
    rw [← eu]
    ring
  refine ⟨⟨u+n,by positivity,e⟩,?_⟩
  intro k g
  have z : u+(n:ℚ)=(k:ℚ) := by
    apply Rat.cast_injective (α:=E)
    rw [← e,Rat.cast_natCast,g]
  by_cases h : k≤n
  · have a : (k:ℚ) ≤ n := by exact_mod_cast h
    linarith
  · have a : (n:ℚ)+1 ≤ k := by exact_mod_cast Nat.lt_of_not_ge h
    linarith

theorem Clock.ns (p : Clock I O s D) : s ≠ 0 := by
  intro h
  have d := p.ds
  rw [h,map_zero] at d
  exact zero_ne_one d

theorem Clock.probe (p : Clock I O s D) {n : ℕ}
    (mz : z∈I) (pole : z∉O) (small : Reduces O (s*z) 0) :
    ∃ q, Probe I O s D (n+1) z q := by
  letI : CharZero (ResidueField O) := p.co.characteristic
  have ns := p.ns
  have nz : z ≠ 0 := by intro h; exact pole (h.symm ▸ O.zero_mem)
  obtain ⟨e,eq,_,v⟩ := pole_inverse pole
  have tiny : Reduces O z⁻¹ 0 := ⟨e,eq_inv_of_mul_eq_one_left eq,v⟩
  obtain ⟨r,hr⟩ : ∃ r, Reduces O (s*D z/z) r :=
    ⟨_,Reduces.self (⟨_,p.log z mz⟩:O)⟩
  have hi : PosIW1i (-r) := by
    apply p.strict _ (inv_mem mz) (inv_ne_zero nz) tiny
    rw [Derivation.leibniz_inv,smul_eq_mul]
    convert hr.neg using 1
    field_simp
    ring
  have lo : PosIW1i (1+r) := by
    apply p.strict _ (mul_mem p.ms mz) (mul_ne_zero ns nz) small
    rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul,p.ds]
    convert (Reduces.one O).add hr using 1
    field_simp
    ring
  obtain ⟨a,b⟩ := step n lo hi
  exact ⟨r+(↑(n+1):ResidueField O),p,n.succ_pos,mz,pole,by rw [add_sub_cancel_right];exact hr,a,b⟩

omit [Algebra ℂ F] in
theorem scale (S : Finset F) (h : ∃ x ∈ S, x ≠ 0) :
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

end QSR.Integration.Ord.AxisField.Lower.Normal0as
