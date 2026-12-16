import LevelsHW0e
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 9600000
set_option maxRecDepth 18000

variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable (h : Ready u m) {O : ValuationSubring K}

def Faces0e (O : ValuationSubring K) (co : ConstantsIn O) : Prop :=
  let a := putConstant co (m.a:ℂ)
  let l := putConstant co (m.lam:ℂ)
  ∃ k₀ : ResidueField O, Reduces O (k h) k₀ ∧ k₀ ≠ 0 ∧
    ((U h ∈ O ∧ ∃ s, Reduces O (U h) s ∧
      28*k₀^4*s+102*a^2-27*a*l*k₀^2=0) ∨
     (U h ∉ O ∧ ∃ s, Reduces O (U h/W h) s ∧ s ≠ 0 ∧ a^2+k₀^4*s^2=0))

theorem faces0e (r : Remaining) (rows : FieldRows h r)
    (alg : IsAlgebraic ℂ (k h)) (co : ConstantsIn O)
    (pr : Principal0b h O co) (sm : Same0d h O) : Faces0e h O co := by
  obtain ⟨c,ra,_,_,_⟩ := pr
  haveI := IntermediateField.isAlgebraic_adjoin_simple alg.isIntegral
  have eq := IntermediateField.eq_bot_of_isAlgClosed_of_isAlgebraic
    (IntermediateField.adjoin ℂ {k h})
  have mk := IntermediateField.mem_adjoin_simple_self ℂ (k h)
  rw [eq] at mk
  obtain ⟨b,hb⟩ := IntermediateField.mem_bot.mp mk
  have nb : b ≠ 0 := (map_ne_zero (algebraMap ℂ K)).mp
    (fun e => (show k h ≠ 0 from inc_ne (curvature_nonzero h)) (hb.symm.trans e))
  have dk : δ (k h) = 0 := by rw [← hb, Derivation.map_algebraMap]
  have rk := co.specialize b
  rw [hb] at rk
  have nk := (map_ne_zero (putConstant co)).mpr nb
  have a := co.specialize (m.a:ℂ)
  have na : putConstant co (m.a:ℂ) ≠ 0 := (map_ne_zero _).mpr (Complex.ofReal_ne_zero.mpr m.a_ne)
  have nw : W h ≠ 0 := by rw [shear h];exact mul_ne_zero (a.nonzero na) c.nj
  have sw : Reduces O (W h)⁻¹ 0 := by
    rw [shear h,mul_inv]
    simpa only [mul_zero] using (a.inv na).mul c.sm
  have mw : Reduces O (j h/δ (j h)*W h) (-1) := by rw [shear h,mul_left_comm];exact ra
  refine ⟨_,rk,nk,?_⟩
  by_cases reg : U h ∈ O
  · have val : Reduces O (U h) _ := Reduces.self (⟨_,reg⟩ : O)
    exact .inl ⟨reg,_,val,finiteH0e h r co rows dk c mw sw rk nk (base0e _ val)⟩
  have nu : U h ≠ 0 := fun e => reg (e.symm ▸ O.zero_mem)
  have up : U h/W h ∈ O := by
    rw [shear h,mul_comm _ (j h),div_mul_eq_div_div,div_eq_mul_inv (U h/j h)]
    exact O.toSubring.mul_mem sm.1 (as_member (a.inv na))
  have down : W h/U h ∈ O := by
    rw [shear h,mul_div_assoc]
    exact O.toSubring.mul_mem (as_member a) (sm.2 reg).1
  obtain ⟨s,rs⟩ := (show ∃ s, Reduces O (U h/W h) s from
    ⟨_,Reduces.self (⟨_,up⟩ : O)⟩)
  have ns : s ≠ 0 := by
    intro e
    have chk := rs.mul (Reduces.self (⟨_,down⟩ : O))
    change Reduces O (U h/W h*(W h/U h)) (s*_) at chk
    rw [e,zero_mul,div_mul_div_cancel₀ nw,div_self nu] at chk
    exact zero_ne_one (chk.unique (Reduces.one O))
  have v : Level0e O (W h) 1 (U h) s := by unfold Level0e; rwa [pow_one]
  exact .inr ⟨reg,_,rs,ns,liveH0e h r co rows dk c mw sw rk nk v ns⟩

end QSR.Integration.Ord.AxisField.Lower

namespace QSR.Integration
open QSR.Target QSR.LocalJet Ord Ord.AxisField Ord.AxisField.Lower
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 8500000

theorem witnessW0e (w : Witness80 0) :
    ∃ (Ω : Set V) (B : Target.Field) (p ψ : Scalar) (u : Target.Field),
    Domain Ω ∧ Equilibrium Ω B p ∧ StrongQS Ω B p ψ u ∧
    ∃ (m : Mark Ω B ψ) (r : Remaining) (h : Ready u m), m.Sections u p r ∧
      FieldRows h r ∧ (∃! P, Seven h (Lead.system m.a m.b m.lam r) P) ∧
      Algebra.trdeg ℂ (intrinsic h) = 1 ∧ PoleDataW0 h ∧
      (IsAlgebraic ℂ (Third.k h) →
        ∀ (O : ValuationSubring K) (co : ConstantsIn O), Third.j h ∉ O → Principal0b h O co ∧ Profile0c h O ∧ Same0d h O ∧ Faces0e h O co) := by
  obtain ⟨Ω,B,p,ψ,u,ho,he,hq,m,r,h,sec,rows,_,_,per,f,_,_,_,_,_,_,l2,_,_,_,_,_,_,sel⟩ := w
  have rank := selectedW0 h sel
  obtain ⟨P,ex⟩ := per.exists
  refine ⟨Ω,B,p,ψ,u,ho,he,hq,m,r,h,sec,rows,per,le_antisymm rank ex.bounds.1,?_,
    fun alg _ co pole => by
      have pr := principal0b h r rows l2 f rank alg co pole
      have pf := profile0c h l2 f rank co pole pr
      have sm := same0d h r rows alg co pr pf
      exact ⟨pr,pf,sm,faces0e h r rows alg co pr sm⟩⟩
  by_cases alg : IsAlgebraic ℂ (Third.k h)
  · have tj : Transcendental ℂ (Third.j h) := (orbit_free h ex.trajectory).resolve_left
      (fun nk => nk alg)
    exact .inr ⟨alg,tj,place_over_field ℂ tj,fun _ co => constantPoleW0 h r rows l2 f rank co alg⟩
  exact .inl ⟨alg,place_over_field ℂ alg,fun _ co => regularPoleW0 h r rows l2 f rank co⟩

end QSR.Integration
