import NextW0f
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 65000000
set_option maxRecDepth 36000

variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable (h : Ready u m) {O : ValuationSubring K}

def Sharp0f (O : ValuationSubring K) (co : ConstantsIn O) : Prop :=
    ∃ b σ : ℂ, algebraMap ℂ K b = k h ∧ b ≠ 0 ∧
      (m.a:ℂ)^2+b^4*σ^2=0 ∧ Reduces O (U h/W h) (putConstant co σ) ∧
      Reduces O (U h - algebraMap ℂ K σ * W h)
        (putConstant co ((m.a:ℂ)*m.lam/(2*b^2)-(m.a:ℂ)^2/b^4)) ∧
      W h * (U h-algebraMap ℂ K σ * W h-
        algebraMap ℂ K ((m.a:ℂ)*m.lam/(2*b^2)-(m.a:ℂ)^2/b^4)) ∈ O

theorem sharp0f (r : Remaining) (rows : FieldRows h r)
    (l2 : intrinsic h = L h 2) (f : Fiber δ (k h) (j h))
    (rank : Algebra.trdeg ℂ (intrinsic h) ≤ 1) (co : ConstantsIn O) (pole : j h ∉ O)
    (alg : IsAlgebraic ℂ (k h)) (pr : Principal0b h O co)
    (fc : Faces0e h O co) (out : U h ∉ O) : Sharp0f h O co := by
  obtain ⟨c,ra,_⟩ := pr
  haveI := IntermediateField.isAlgebraic_adjoin_simple alg.isIntegral
  have eq := IntermediateField.eq_bot_of_isAlgClosed_of_isAlgebraic
    (IntermediateField.adjoin ℂ {k h})
  have mk := IntermediateField.mem_adjoin_simple_self ℂ (k h)
  rw [eq] at mk
  obtain ⟨b,hb⟩ := IntermediateField.mem_bot.mp mk
  have nb : b ≠ 0 := (map_ne_zero (algebraMap ℂ K)).mp
    (fun e => (show k h ≠ 0 from inc_ne (curvature_nonzero h)) (hb.symm.trans e))
  obtain ⟨k₀,rk,nk,p⟩ := fc
  obtain ⟨_,s,rs,ns,sq⟩ := p.resolve_left (fun p => out p.1)
  have rb := co.specialize b
  rw [hb] at rb
  rw [rk.unique rb] at sq
  obtain ⟨σ,hs,rel⟩ := choose0f co nb sq
  rw [← hs] at rs ns sq
  have mw : Reduces O (j h/δ (j h)*W h) (-1) := by rw [shear h,mul_left_comm];exact ra
  exact ⟨b,σ,hb,nb,rel,rs,first_face0f h r rows l2 f rank co pole c mw hb nb rs ns sq,
    second_face0f h r rows l2 f rank co pole c mw hb nb rs ns sq⟩

end QSR.Integration.Ord.AxisField.Lower

namespace QSR.Integration
open QSR.Target QSR.LocalJet Ord Ord.AxisField Ord.AxisField.Lower
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 8500000

theorem witnessSharp0f (w : Witness80 0) :
    ∃ (Ω : Set V) (B : Target.Field) (p ψ : Scalar) (u : Target.Field),
    Domain Ω ∧ Equilibrium Ω B p ∧ StrongQS Ω B p ψ u ∧
    ∃ (m : Mark Ω B ψ) (r : Remaining) (h : Ready u m), m.Sections u p r ∧
      FieldRows h r ∧ (∃! P, Seven h (Lead.system m.a m.b m.lam r) P) ∧
      Algebra.trdeg ℂ (intrinsic h) = 1 ∧ PoleDataW0 h ∧
      (IsAlgebraic ℂ (Third.k h) →
        Transcendental ℂ (U h) ∧
        (∃ (O : ValuationSubring K) (co : ConstantsIn O), U h ∉ O ∧ W h ∉ O ∧
          ∃ k₀ s : IsLocalRing.ResidueField O, Reduces O (Third.k h) k₀ ∧ k₀ ≠ 0 ∧
            Reduces O (U h/W h) s ∧ s ≠ 0 ∧
            (putConstant co (m.a:ℂ))^2+k₀^4*s^2=0) ∧
        (∀ (O : ValuationSubring K), ConstantsIn O → U h ∉ O → W h ∉ O) ∧
        (∀ (O : ValuationSubring K) (co : ConstantsIn O), Third.j h ∉ O →
          Principal0b h O co ∧ Profile0c h O ∧ Same0d h O ∧ Faces0e h O co ∧
          (U h ∉ O → Sharp0f h O co))) := by
  obtain ⟨Ω,B,p,ψ,u,ho,he,hq,m,r,h,sec,rows,_,_,per,f,_,_,_,_,_,_,l2,_,_,_,_,_,_,sel⟩ := w
  have rank := selectedW0 h sel
  obtain ⟨P,ex⟩ := per.exists
  refine ⟨Ω,B,p,ψ,u,ho,he,hq,m,r,h,sec,rows,per,le_antisymm rank ex.bounds.1,?_,
    fun alg => by
      have tr := transcendentalU0e h ex.trajectory alg
      have all (O : ValuationSubring K) (co : ConstantsIn O) (pole : Third.j h ∉ O) :
          Principal0b h O co ∧ Profile0c h O ∧ Same0d h O ∧ Faces0e h O co ∧
            (U h ∉ O → Sharp0f h O co) := by
        have pr := principal0b h r rows l2 f rank alg co pole
        have pf := profile0c h l2 f rank co pole pr
        have sm := same0d h r rows alg co pr pf
        have fc := faces0e h r rows alg co pr sm
        exact ⟨pr,pf,sm,fc,sharp0f h r rows l2 f rank co pole alg pr fc⟩
      refine ⟨tr,?_,fun _ => poleU0e h r rows l2 f rank alg,all⟩
      obtain ⟨O,co,out⟩ := place_over_field ℂ tr
      have sw := poleU0e h r rows l2 f rank alg co out
      have sj : Third.j h ∉ O := by
        intro mem
        apply sw
        rw [Ord.AxisField.Lower.shear h]
        exact O.toSubring.mul_mem (co _) mem
      obtain ⟨k₀,rk,nk,x⟩ := (all O co sj).2.2.2.1
      obtain ⟨_,s,rs,ns,eq⟩ := x.resolve_left (fun p => out p.1)
      exact ⟨O,co,out,sw,k₀,s,rk,nk,rs,ns,eq⟩⟩
  by_cases alg : IsAlgebraic ℂ (Third.k h)
  · have tj : Transcendental ℂ (Third.j h) := (orbit_free h ex.trajectory).resolve_left
      (fun nk => nk alg)
    exact .inr ⟨alg,tj,place_over_field ℂ tj,fun _ co => constantPoleW0 h r rows l2 f rank co alg⟩
  exact .inl ⟨alg,place_over_field ℂ alg,fun _ co => regularPoleW0 h r rows l2 f rank co⟩

end QSR.Integration

