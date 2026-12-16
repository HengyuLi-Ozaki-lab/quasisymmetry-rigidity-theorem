import ShiftBE
import RejectBE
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

theorem impossible {α β γ ω θ δ w : ResidueField O}
    (st : Stage O (ρ^2) σ)
    (rw : Reduces O (σ 1) w) (nw : w≠0)
    (h : Profile O σ ρ R S α β γ ω θ δ) (v : Bound O σ ρ R S)
    (sr : Reduces O R 0) (sm : S∈O) (e : ρ=coreBB σ) (u : Reduced O σ ρ R S) : False := by
  obtain ⟨center,rat⟩ := normalized st h v sr sm e u
  let τ := normal σ ρ
  let τ' := unmove τ
  obtain ⟨a,ra,na⟩ := st.a
  obtain ⟨t,rt,nt⟩ := st.t
  have q : τ' 0^2= -1 := center.sq
  have r1 : Reduces O (τ' 1) w := rw
  have r2 : Reduces O (τ' 2) a := ra
  have r14 : Reduces O (τ' 14) t := rt
  refine reject center.plain q st.co r1 r2 r14 nw na nt center.un9 center.un11 center.un12
    center.v10 center.v13 rat.nt ?_
  intro D nd d
  have er : σ=place replace τ := replace_right v.at₀.sq e v.at₀.nr (rt.nonzero nt) rat.nx
  have k := rat.values er center.sq u nd d
  have em : (fun j => (move j).eval τ')=τ := unmove_right τ
  simp only [arcG,arcB,arcC,arcK,evalMap]
  change Tiny134 O D (bodyG.eval (place move (unmove τ))) ∧
    Tiny134 O D (bodyB.eval (place move (unmove τ))) ∧
    Tiny134 O D (bodyC.eval (place move (unmove τ))) ∧
    Tiny134 O D (bodyK.eval (place move (unmove τ)))
  rw [unmove_right]
  exact k

end ZeroBE
end QSR.Integration.Ord.AxisField.Lower.OriginAS
