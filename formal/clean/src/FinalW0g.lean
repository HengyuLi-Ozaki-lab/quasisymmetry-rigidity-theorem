import RealityW0g
import SecondW0g
import ErrorW0g
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 30000000
set_option maxRecDepth 36000

variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable (h : Ready u m) (r : Remaining) {O : ValuationSubring K}

def Sharp0g (O : ValuationSubring K) (co : ConstantsIn O) : Prop :=
  r.p₂ 1 = 0 ∧
  ∃ b σ : ℂ, algebraMap ℂ K b = k h ∧ b ≠ 0 ∧
    8*profileN0g r m.a m.b m.lam b + 5*(m.a:ℂ)*b^2 - 21*(m.a:ℂ)*(m.lam:ℂ)^2 = 0 ∧
    (m.a:ℂ)^2+b^4*σ^2=0 ∧ Reduces O (U h/W h) (putConstant co σ) ∧
    let β := center0g m.a m.lam b
    let γ := σ*((m.lam:ℂ)^2-b^2)*5/128
    let Y := W h*(U h-algebraMap ℂ K σ * W h-algebraMap ℂ K β)
    Reduces O Y (putConstant co γ) ∧ W h*(Y-algebraMap ℂ K γ) ∈ O

theorem sharp0g (rows : FieldRows h r) (co : ConstantsIn O)
    (pr : Principal0b h O co) (sf : Sharp0f h O co) : Sharp0g h r O co := by
  obtain ⟨clock,ra,_⟩ := pr
  obtain ⟨b,s,hk,nk,rel,rs,_,my⟩ := sf
  have ns : s ≠ 0 := by
    intro z
    rw [z,zero_pow (by decide : 2 ≠ 0),mul_zero,add_zero] at rel
    exact pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr m.a_ne) rel
  have mw : Reduces O (j h/δ (j h)*W h) (-1) := by rw [shear h,mul_left_comm];exact ra
  have nw := right_ne_zero_of_mul (mw.nonzero (neg_ne_zero.mpr one_ne_zero))
  have sw : Reduces O (W h)⁻¹ 0 := by
    have ra' := co.specialize (m.a:ℂ)
    have na : putConstant co (m.a:ℂ) ≠ 0 := (map_ne_zero _).mpr (Complex.ofReal_ne_zero.mpr m.a_ne)
    rw [shear h,mul_inv]
    simpa only [mul_zero] using (ra'.inv na).mul clock.sm
  have rt : Reduces O (j h/δ (j h)/(W h)⁻¹) (-1) := by rw [div_inv_eq_mul];exact mw
  obtain ⟨ry,eq⟩ := second0g h r rows hk nk ns rel co clock rfl (inv_ne_zero nw) sw rt my
  have bound := error0g h r rows hk nk ns rel co clock rfl (inv_ne_zero nw) sw rt ry
  obtain ⟨z,q,c⟩ := reality0g h r hk nk rel eq
  rw [c] at ry bound
  exact ⟨z,b,s,hk,nk,q,rel,rs,ry,bound⟩

end QSR.Integration.Ord.AxisField.Lower

namespace QSR.Integration
open QSR.Target QSR.LocalJet Ord Ord.AxisField Ord.AxisField.Lower
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 8500000

theorem witnessSharp0g (w : Witness80 0) :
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
          (U h ∉ O → Sharp0f h O co ∧ Sharp0g h r O co))) := by
  obtain ⟨Ω,B,p,ψ,u,ho,he,hq,m,r,h,sec,rows,_,_,per,f,_,_,_,_,_,_,l2,_,_,_,_,_,_,sel⟩ := w
  have rank := selectedW0 h sel
  obtain ⟨P,ex⟩ := per.exists
  refine ⟨Ω,B,p,ψ,u,ho,he,hq,m,r,h,sec,rows,per,le_antisymm rank ex.bounds.1,?_,
    fun alg => by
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

