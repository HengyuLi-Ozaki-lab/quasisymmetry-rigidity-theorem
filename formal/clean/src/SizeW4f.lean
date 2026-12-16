import BlocksW4f
import DerivativeW4f
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 1600000000
set_option maxRecDepth 230000

namespace Drift4d

variable {O : ValuationSubring K} {M : IntermediateField ℂ K} {r A E F s : K}

theorem Blocks.bounded (h : Blocks O M r s A E F) : F/s ∈ O := by
  obtain ⟨X,Y,Z,x,y,z,g,_⟩ := h
  have w := as_member g
  rw [sub_div] at w
  have t := O.add_mem _ ((X+Y+Z)/s) w (by rw [add_div,add_div]; exact O.add_mem _ _ (O.add_mem _ _ x.2.1 y.2.1) z.2.1)
  rwa [sub_add_cancel] at t

theorem Blocks.reflect (h : Blocks O M r s A E F) (c : Transport4c.Clock O M r)
    (small : Tiny134 O s F) : Tiny134 O s A ∧ Tiny134 O s E := by
  obtain ⟨_,_,_,x,y,z,g,w⟩ := h
  obtain ⟨a,b,d⟩ := isolate c x y z (small.right140 g)
  exact w a b d

noncomputable def ExactSize (O : ValuationSubring K) (M : IntermediateField ℂ K)
    (r A E F : K) : Prop :=
  F ∈ M ∧ F ≠ 0 ∧ A/F ∈ O ∧ E/F ∈ O ∧
  Tiny134 O F (D r (D r (D r F))-D r F) ∧
  (∀ s, A/s ∈ O → E/s ∈ O → F/s ∈ O ∧ Blocks O M r s A E F) ∧
  ∃ X Y Z : K, Phase O M r F 0 X ∧ Phase O M r F (-1) Y ∧ Phase O M r F 1 Z ∧
    Tiny134 O F (F-(X+Y+Z)) ∧
    Tiny134 O F (D r F-(Z-Y)) ∧ Tiny134 O F (D r (D r F)-(Z+Y))

theorem exactSize (c : Transport4c.Clock O M r) (na : A ≠ 0) (ne : E ≠ 0)
    (mf : F ∈ M) (all : ∀ s, A/s ∈ O → E/s ∈ O → Blocks O M r s A E F) :
    ExactSize O M r A E F := by
  have middle : ∃ s : K, s ≠ 0 ∧ A/s ∈ O ∧ E/s ∈ O ∧ (s=A ∨ s=E) := by
    rcases O.mem_or_inv_mem (A/E) with e|e
    · exact ⟨E,ne,e,by rw [div_self ne]; exact O.one_mem,.inr rfl⟩
    · rw [inv_div] at e
      exact ⟨A,na,by rw [div_self na]; exact O.one_mem,e,.inl rfl⟩
  obtain ⟨s,ns,ma,me,side⟩ := middle
  have grp := all s ma me
  have big : ¬ Tiny134 O s F := by
    intro t
    obtain ⟨a,b⟩ := grp.reflect c t
    have ss : Tiny134 O s s := by rcases side with rfl|rfl <;> assumption
    unfold Tiny134 at ss
    rw [div_self ns] at ss
    exact one_ne_zero ((Reduces.one O).unique ss)
  have nf : F ≠ 0 := by
    intro z
    rw [z] at big
    exact big (Tiny134.zero140 _ _)
  have inv := move141 grp.bounded big (by rw [div_self nf];exact O.one_mem)
  have va := moveRatioW4a ns ma inv
  have ve := moveRatioW4a ns me inv
  obtain ⟨X,Y,Z,x,y,z,g,_⟩ := all F va ve
  obtain ⟨h,k,l⟩ := shifts c mf x y z g
  exact ⟨mf,nf,va,ve,l,fun s a e => ⟨(all s a e).bounded,all s a e⟩,X,Y,Z,x,y,z,g,h,k⟩

end Drift4d
end QSR.Integration.Ord.AxisField.Lower

