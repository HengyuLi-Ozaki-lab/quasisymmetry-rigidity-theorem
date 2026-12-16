import Forms139
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 900000000
set_option maxRecDepth 190000

theorem max139 {O : ValuationSubring K} {U F L M N X V B A : K}
    (na : A ≠ 0)
    (kill : ∀ s : K, U/s ∈ O → F/s ∈ O → L/s ∈ O → M/s ∈ O → N/s ∈ O →
      X/s ∈ O → V/s ∈ O → B/s ∈ O → A/s ∈ O →
      Tiny134 O s X → Tiny134 O s V → Tiny134 O s B → Tiny134 O s A →
      Tiny134 O s U ∧ Tiny134 O s F ∧ Tiny134 O s L ∧ Tiny134 O s M ∧ Tiny134 O s N) :
    ∃ s : K, s ≠ 0 ∧ U/s ∈ O ∧ F/s ∈ O ∧ L/s ∈ O ∧ M/s ∈ O ∧ N/s ∈ O ∧
      X/s ∈ O ∧ V/s ∈ O ∧ B/s ∈ O ∧ A/s ∈ O ∧
      (¬ Tiny134 O s X ∨ ¬ Tiny134 O s V ∨ ¬ Tiny134 O s B ∨ ¬ Tiny134 O s A) := by
  classical
  let S : Finset K := {U,F,L,M,N,X,V,B,A}
  obtain ⟨s,ms,ns,dom⟩ := scale138 (O:=O) S ⟨A,by simp [S],na⟩
  have hu := dom U (by simp [S])
  have hf := dom F (by simp [S])
  have hl := dom L (by simp [S])
  have hm := dom M (by simp [S])
  have hn := dom N (by simp [S])
  have hx := dom X (by simp [S])
  have hv := dom V (by simp [S])
  have hb := dom B (by simp [S])
  have ha := dom A (by simp [S])
  refine ⟨s,ns,hu,hf,hl,hm,hn,hx,hv,hb,ha,?_⟩
  by_contra! bad
  obtain ⟨tx,tv,tb,ta⟩ := bad
  obtain ⟨tu,tf,tl,tm,tn⟩ := kill s hu hf hl hm hn hx hv hb ha tx tv tb ta
  have tiny : Tiny134 O s s := by
    simp only [S,Finset.mem_insert,Finset.mem_singleton] at ms
    rcases ms with e|e|e|e|e|e|e|e|e <;> subst s <;> assumption
  unfold Tiny134 at tiny
  rw [div_self ns] at tiny
  exact one_ne_zero ((Reduces.one O).unique tiny)

end QSR.Integration.Ord.AxisField.Lower
