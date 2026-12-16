import QSR.Release2.a3_turn.turn_coverage
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue

noncomputable section
namespace QSR.FrontCramer
open QSR.LocalJet QSR.Target QSR.RotationVariation QSR.FluxTransport Set Filter
open scoped Topology
open private positive_strength from QSR.Release2.a3_divergence.physical_cramer

theorem normalized_directional (B : Field) (f : Scalar) (x : V) :
    act (eField B) f x=(Real.sqrt (strength B x))⁻¹*act B f x := by
  change fderiv ℝ f x ((Real.sqrt (strength B x))⁻¹ • B x)=_
  rw [map_smul]
  rfl

/-- A single actual magnetic trajectory realizes the two surface extrema in
finite magnetic time. The ordered arc follows +B even if it first meets the
maximum. Its interior contains a strictly nonzero normalized derivative. -/
theorem regular_level_minmax_turn {Ω : Set V} {B u : Field} {p ψ f : Scalar}
    (dom : Domain Ω) (he : Equilibrium Ω B p) (qs : StrongQS Ω B p ψ u) {y : V}
    (iy : y∈Ω) (ry : grad ψ y≠0)
    (df : ∀ x∈{z∈closure Ω | ψ z=ψ y},DifferentiableAt ℝ f x)
    (uf : ∀ x∈{z∈closure Ω | ψ z=ψ y},act u f x=0)
    (different : ∃ x∈{z∈closure Ω | ψ z=ψ y},∃ w∈{z∈closure Ω | ψ z=ψ y},f x≠f w) :
    let S := {z∈closure Ω | ψ z=ψ y}
    ∃ (γ : ℝ→V) (a b c : ℝ), a<c ∧ c<b ∧ (∀ s,γ s∈S) ∧
      (∀ s,HasDerivAt γ (B (γ s)) s) ∧
      ((f (γ a)<f (γ b) ∧ ∀ x∈S,f (γ a)≤f x ∧ f x≤f (γ b)) ∨
       (f (γ b)<f (γ a) ∧ ∀ x∈S,f (γ b)≤f x ∧ f x≤f (γ a))) ∧
      act B f (γ a)=0 ∧ act B f (γ b)=0 ∧
      act B f (γ c)=(f (γ b)-f (γ a))/(b-a) ∧
      act (eField B) f (γ a)=0 ∧ act (eField B) f (γ b)=0 ∧ act (eField B) f (γ c)≠0 := by
  intro S
  obtain ⟨compact,inside,regular⟩ := tokamak_regular_level_geometry dom qs.flux iy ry
  have ne : S.Nonempty := ⟨y,subset_closure iy,rfl⟩
  have cont : ContinuousOn f S := fun x hx => (df x hx).continuousAt.continuousWithinAt
  obtain ⟨z,iz,minimal⟩ := compact.exists_isMinOn ne cont
  obtain ⟨w,iw,maximal⟩ := compact.exists_isMaxOn ne cont
  have mi := isMinOn_iff.mp minimal
  have ma := isMaxOn_iff.mp maximal
  have strict : f z<f w := by
    refine lt_of_le_of_ne (mi w iw) ?_
    intro same
    obtain ⟨p,hp,q,hq,pq⟩ := different
    exact pq (le_antisymm ((ma p hp).trans (same ▸ mi q hq)) ((ma q hq).trans (same ▸ mi p hp)))
  obtain ⟨s,t,η,γ,η0,γ0,γt,memη,dη,memγ,dγ⟩ := regular_level_arcs dom he qs
    (inside iz) (regular z iz) iw.1 (iw.2.trans iz.2.symm)
  have ηS (k : ℝ) : η k∈S := ⟨(memη k).1,(memη k).2.trans iz.2⟩
  have γS (k : ℝ) : γ k∈S := ⟨(memγ k).1,(memγ k).2.trans iz.2⟩
  have dgη (k : ℝ) : HasDerivAt (f ∘ η) 0 k := (uf _ (ηS k)) ▸ (df _ (ηS k)).hasFDerivAt.comp_hasDerivAt k (dη k)
  have lo : f (γ 0)=f z := by
    rw [γ0,←η0]
    exact is_const_of_deriv_eq_zero (fun k => (dgη k).differentiableAt) (fun k => (dgη k).deriv) s 0
  have top : f (γ t)=f w := congrArg f γt
  have deriv (k : ℝ) : HasDerivAt (f ∘ γ) (act B f (γ k)) k := (df _ (γS k)).hasFDerivAt.comp_hasDerivAt k (dγ k)
  have minAt : IsLocalMin (f ∘ γ) 0 := Eventually.of_forall (fun k => by change f (γ 0)≤f (γ k);rw [lo];exact mi _ (γS k))
  have maxAt : IsLocalMax (f ∘ γ) t := Eventually.of_forall (fun k => by change f (γ k)≤f (γ t);rw [top];exact ma _ (γS k))
  have v0 := minAt.hasDerivAt_eq_zero (deriv 0)
  have vt := maxAt.hasDerivAt_eq_zero (deriv t)
  have nn : t≠0 := fun eq => (ne_of_lt strict) (lo.symm.trans (eq ▸ top))
  let a := min 0 t
  let b := max 0 t
  have bounds : ((f (γ a)<f (γ b) ∧ ∀ x∈S,f (γ a)≤f x ∧ f x≤f (γ b)) ∨
       (f (γ b)<f (γ a) ∧ ∀ x∈S,f (γ b)≤f x ∧ f x≤f (γ a))) ∧
       a<b ∧ act B f (γ a)=0 ∧ act B f (γ b)=0 := by
    rcases lt_or_gt_of_ne nn with neg|pos
    · simp only [a,b,min_eq_right neg.le,max_eq_left neg.le]
      exact ⟨Or.inr ⟨lo ▸ top ▸ strict,fun x hx => ⟨lo ▸ mi x hx,top ▸ ma x hx⟩⟩,neg,vt,v0⟩
    · simp only [a,b,min_eq_left pos.le,max_eq_right pos.le]
      exact ⟨Or.inl ⟨lo ▸ top ▸ strict,fun x hx => ⟨lo ▸ mi x hx,top ▸ ma x hx⟩⟩,pos,v0,vt⟩
  obtain ⟨bracket,ord,va,vb⟩ := bounds
  obtain ⟨c,hc,slope⟩ := exists_hasDerivAt_eq_slope (f ∘ γ) (fun k => act B f (γ k))
    ord (fun k _ => (deriv k).continuousAt.continuousWithinAt) (fun k _ => deriv k)
  have distinct : f (γ b)≠f (γ a) := bracket.elim (fun h => h.1.ne') (fun h => h.1.ne)
  have vc : act B f (γ c)≠0 := slope ▸ div_ne_zero (sub_ne_zero.mpr distinct) (sub_ne_zero.mpr ord.ne')
  refine ⟨γ,a,b,c,hc.1,hc.2,γS,dγ,bracket,va,vb,slope,?_,?_,?_⟩
  · rw [normalized_directional,va,mul_zero]
  · rw [normalized_directional,vb,mul_zero]
  · rw [normalized_directional]
    exact mul_ne_zero (inv_ne_zero (Real.sqrt_pos.mpr (positive_strength he (inside (γS c)))).ne') vc

#print axioms normalized_directional
#print axioms regular_level_minmax_turn
end QSR.FrontCramer
