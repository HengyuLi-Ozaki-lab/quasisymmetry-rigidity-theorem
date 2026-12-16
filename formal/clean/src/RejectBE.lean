import AdjBE
import JetSoundBE
import PicksBE
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.OriginAS
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack First2x First2z Force2aa
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 180000000
set_option maxRecDepth 85000
attribute [local instance] czW1f

open OriginAG
set_option maxHeartbeats 3200000000
set_option maxRecDepth 235000
namespace ZeroBE

open CutBB
variable {Ω : Set QSR.LocalJet.V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {η ρ R S T : K} {σ : ℕ → K}

noncomputable def magnify (σ : ℕ → K) (D : K) (j : ℕ) :=
  if j=9 ∨ j=11 ∨ j=12 then σ j/D else if j=13 then σ 13^2/D else σ j

theorem reject (m : ∀j, σ j∈O) (sq : σ 0^2= -1) (co : ConstantsIn O)
    {w a t : ResidueField O} (rw : Reduces O (σ 1) w)
    (ra : Reduces O (σ 2) a) (rt : Reduces O (σ 14) t)
    (nw : w≠0) (na : a≠0) (nt : t≠0)
    (s9 : Reduces O (σ 9) 0) (s11 : Reduces O (σ 11) 0) (s12 : Reduces O (σ 12) 0)
    (s10 : Reduces O (σ 10) 0) (s13 : Reduces O (σ 13) 0) (n13 : σ 13≠0)
    (low : ∀ D, D≠0 → σ 13^2/D∈O →
      Tiny134 O D (arcG.eval σ) ∧ Tiny134 O D (arcB.eval σ) ∧
      Tiny134 O D (arcC.eval σ) ∧ Tiny134 O D (arcK.eval σ)) : False := by
  have t2 := s13.pow 2
  rw [zero_pow (by decide : 2≠0)] at t2
  obtain ⟨D,nd,sd,A,B,C,L,v9,v11,v12,v13,main⟩ := pick4 (pow_ne_zero _ n13) s9 s11 s12 t2
  let τ := magnify σ D
  have ms : ∀ j, τ j∈O := by
    intro j
    change magnify σ D j∈O
    unfold magnify
    split
    · next h =>
      rcases h with rfl|rfl|rfl
      · exact as_member v9
      · exact as_member v11
      · exact as_member v12
    · split
      · exact as_member v13
      · exact m _
  have f : Scaled O σ τ D :=
    ⟨nd,sd,s13,s10,fun j hj => if_pos hj,rfl,fun j hn hn' => by
      change magnify σ D j=_
      unfold magnify
      rw [if_neg hn,if_neg hn'],ms⟩
  obtain ⟨g,b,c,k⟩ := low D nd (as_member v13)
  have o : Obstruction O τ := ⟨jetSound f sq g arcCheckG,jetSound f sq b arcCheckB,
    jetSound f sq c arcCheckC,jetSound f sq k arcCheckK⟩
  have q : τ 0^2= -1 := sq
  rcases main with h9|h11|h12|h13
  · exact h9 (v9.unique (o.zero9 ms q co rw ra rt nw na nt))
  · exact h11 (v11.unique (o.zero11 ms q co rw ra rt nw na nt))
  · exact h12 (v12.unique (o.zero12 ms q co rw ra rt nw na nt))
  · exact h13 (v13.unique (o.zero13 ms q co rw ra rt nw na nt))

end ZeroBE
end QSR.Integration.Ord.AxisField.Lower.OriginAS
