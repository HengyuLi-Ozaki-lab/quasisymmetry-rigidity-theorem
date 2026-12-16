import EndsW0j
noncomputable section
namespace QSR.Integration
open QSR.Target QSR.LocalJet Ord Ord.AxisField Ord.AxisField.Lower
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 8500000

theorem witnessFree0j (w : Witness80 0) :
    ∃ (Ω : Set V) (B : Target.Field) (p ψ : Scalar) (u : Target.Field),
    Domain Ω ∧ Equilibrium Ω B p ∧ StrongQS Ω B p ψ u ∧
    ∃ (m : Mark Ω B ψ) (r : Remaining) (h : Ready u m), m.Sections u p r ∧
      FieldRows h r ∧ (∃! P, Seven h (Lead.system m.a m.b m.lam r) P) ∧
      Algebra.trdeg ℂ (intrinsic h) = 1 ∧ PoleDataW0 h ∧
      Transcendental ℂ (Third.k h) ∧ Transcendental ℂ (W h) ∧ Bounded0i h ∧ EndsW0j h := by
  obtain ⟨Ω,B,p,ψ,u,ho,he,hq,m,r,h,sec,rows,_,_,per,f,_,_,_,_,_,_,l2,_,_,_,_,_,_,sel⟩ := w
  have rank := selectedW0 h sel
  obtain ⟨P,ex⟩ := per.exists
  have tk : Transcendental ℂ (Third.k h) := by
    intro alg
    have tr := transcendentalU0e h ex.trajectory alg
    have all (O : ValuationSubring K) (co : ConstantsIn O) (pole : Third.j h ∉ O) :
        Principal0b h O co ∧ Profile0c h O ∧ Same0d h O ∧ Faces0e h O co ∧
          (U h ∉ O → Sharp0f h O co ∧ Sharp0g h r O co) := by
      have pr := principal0b h r rows l2 f rank alg co pole
      have pf := profile0c h l2 f rank co pole pr
      have sm := same0d h r rows alg co pr pf
      have fc := faces0e h r rows alg co pr sm
      refine ⟨pr,pf,sm,fc,fun out => ?_⟩
      have sf := sharp0f h r rows l2 f rank co pole alg pr fc out
      exact ⟨sf,sharp0g h r rows co pr sf⟩
    obtain ⟨O,co,out⟩ := place_over_field ℂ tr
    have sw := poleU0e h r rows l2 f rank alg co out
    have sj : Third.j h ∉ O := by
      intro mem
      apply sw
      rw [Ord.AxisField.Lower.shear h]
      exact O.toSubring.mul_mem (co _) mem
    have up := fun O => poleU0e h r rows l2 f rank alg (O:=O)
    have sh := ((all O co sj).2.2.2.2 out).2
    exact noCubic0h h r rows tr (cubic0g h r rows l2 f rank ⟨O,co,sh⟩ all up)
  have bd := bounded0i h r rows l2 f rank
  have pole : PoleDataW0 h := .inl ⟨tk,place_over_field ℂ tk,
    fun _ co => regularPoleW0 h r rows l2 f rank co⟩
  exact ⟨Ω,B,p,ψ,u,ho,he,hq,m,r,h,sec,rows,per,le_antisymm rank ex.bounds.1,
    pole,tk,freeW0i h tk bd,bd,endsW0j h r rows l2 f rank⟩

end QSR.Integration
