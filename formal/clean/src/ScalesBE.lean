import ProfileBE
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

variable {α β γ ω θ δ : ResidueField O}

theorem Profile.bound (st : Stage O (ρ^2) σ) (mv : DeepMotion h O η σ)
    (tan : Tangent69 h O η) (a : At O σ ρ) (nr : R≠0) (ns : S≠0)
    (rr : R∈O) (v : Profile O σ ρ R S α β γ ω θ δ) :
    Bound O σ ρ R S := by
  obtain ⟨t,rt,nt⟩ := st.t
  have vr := v.a.div rt nt
  have vs := v.c.div rt nt
  rw [div_right_comm,mul_div_cancel_right₀ _ (rt.nonzero nt)] at vr vs
  have yh := as_member v.y
  have zh := as_member v.z
  have dY : σ 15/(ρ^2*R)∈O := by
    have q := differential_bound tan (mv.old.inside 11 (by decide)) yh
    rwa [mv.old.drive 11 (by decide),velocitySlot11] at q
  have dH : σ 16/(ρ^2*R)∈O := by
    have q := differential_bound tan (mv.old.inside 12 (by decide)) zh
    rwa [mv.old.drive 12 (by decide),velocitySlot12] at q
  have ddH : σ 17/(ρ^2*R)∈O := by
    have q := differential_bound tan mv.old.ih dH
    rwa [mv.old.dh] at q
  refine ⟨a,nr,ns,st.nz,rr,as_member v.d,as_member vr,as_member vs,?_⟩
  intro j hj
  by_cases h9 : j=9
  · subst j
    simp only [bare,markV,large,if_true,if_pos rfl,if_neg (by decide :
      ¬((9:ℕ)=10 ∨ 9=11 ∨ 9=12 ∨ 9=15 ∨ 9=16 ∨ 9=17))]
    simp [pow_zero,pow_one,div_self st.nz]
    exact one_mem O
  by_cases k : j=10 ∨ j=11 ∨ j=12 ∨ j=15 ∨ j=16 ∨ j=17
  · simp only [bare,markV,large,if_neg h9,if_pos k,pow_zero,pow_one,mul_one]
    rcases k with rfl|rfl|rfl|rfl|rfl|rfl
    · have e : wt 10=1 := rfl
      rw [e,pow_one]
      exact as_member v.x
    · exact yh
    · exact zh
    · exact dY
    · exact dH
    · exact ddH
  simp only [bare,markV,large,if_neg h9,if_neg k,pow_zero,mul_one]
  exact a.val j hj

theorem scales (st : Stage O (ρ^2) σ) (mv : DeepMotion h O η σ)
    (tan : Tangent69 h O η) (np : ρ≠0) (sp : Reduces O ρ 0)
    (x : Reduces O (σ 10/ρ) 0) (y : Reduces O (σ 11/ρ^2) 0)
    (z : Reduces O (σ 12/ρ^2) 0) (a : Reduces O (σ 9*σ 14/ρ^2) 0) :
    ∃ R S, Bound O σ ρ R S ∧ Reduces O R 0 ∧ S∈O ∧
      ∃ α β γ ω θ δ, Profile O σ ρ R S α β γ ω θ δ := by
  obtain ⟨_,rt,nt⟩ := st.t
  have nv := div_ne_zero (mul_ne_zero st.nz (rt.nonzero nt)) (pow_ne_zero 2 np)
  obtain ⟨R,nr,sr,α,β,γ,ω,rx,ry,rz,rv,first⟩ := pick4 nv x y z a
  have sr2 := sr.pow 2
  rw [zero_pow (by decide : 2≠0)] at sr2
  obtain ⟨S,ns,ss,θ,δ,rc,rd,last⟩ := pick2 (pow_ne_zero _ nr) a sr2
  rw [div_div] at rx ry rz rv rc
  have pr : Profile O σ ρ R S α β γ ω θ δ := ⟨rx,ry,rz,rv,rc,rd,first,last⟩
  exact ⟨R,S,pr.bound st mv tan (frame_at (squareFrame st np sp)) nr ns (as_member sr),
     sr,as_member ss,α,β,γ,ω,θ,δ,pr⟩

theorem cut9 (a : Bound O σ ρ R S) (link : σ 9*(8*ρ)=η) :
    Tiny134 O (σ 9*(ρ^9*(R^2*S))) (η^4) := by
  have np := a.at₀.nr
  have nr := a.nr
  have ns := a.ns
  have nv := a.nv
  have term := O.toSubring.mul_mem (O.pow_mem a.vr 2) a.vs
  have m := smulW1f a.at₀.sr
    (O.toSubring.mul_mem (O.pow_mem (show (8:K)∈O from natCast_mem O.toSubring 8) 4) term)
  unfold Tiny134
  rw [←link]
  rw [div_pow,div_mul_div_comm,←mul_div_assoc,←mul_div_assoc] at m
  convert m using 1
  apply (div_eq_div_iff (by repeat' first | assumption | apply mul_ne_zero | apply pow_ne_zero)
    (by repeat' first | assumption | apply mul_ne_zero | apply pow_ne_zero)).mpr
  ring

end ZeroBE
end QSR.Integration.Ord.AxisField.Lower.OriginAS
