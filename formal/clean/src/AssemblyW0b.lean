import SolveW0b
import TorsionW0b
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 9600000
set_option maxRecDepth 18000

variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable (h : Ready u m) {O : ValuationSubring K}

/-- The principal part at each shear pole in the constant curvature branch.
All assertions, including the infinite sequence of jet limits, are at the
same valuation of the original measured field. -/
def Principal0b (O : ValuationSubring K) (co : ConstantsIn O) : Prop :=
  let μ := j h / δ (j h)
  Clock0b h O μ (-1) ∧
  Reduces O (realInclusion m.a*(μ*j h)) (-1) ∧
  Reduces O (δ (j h)/j h^2) (-putConstant co (m.a:ℂ)) ∧
  (∀ n : ℕ, Reduces O (μ^n*δ^[n] (j h)/j h) (n.factorial:ResidueField O)) ∧
  Reduces O (U h / j h^2) 0

theorem principal0b (r : Remaining) (rows : FieldRows h r)
    (l2 : intrinsic h = L h 2) (f : Fiber δ (k h) (j h))
    (rank : Algebra.trdeg ℂ (intrinsic h) ≤ 1)
    (alg : IsAlgebraic ℂ (k h)) (co : ConstantsIn O)
    (out : j h ∉ O) : Principal0b h O co := by
  obtain ⟨l,c⟩ := clock0b h l2 f rank co out (constantPoleW0 h r rows l2 f rank co alg out)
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
  obtain ⟨rfl',ab,dj⟩ := solve0b h r rows co rk nk dk c
  rw [rfl'] at c
  exact ⟨c,ab,dj,factorial0b h c,torsion0b h co rk nk c.nj c.sm dj⟩

end QSR.Integration.Ord.AxisField.Lower

namespace QSR.Integration
open QSR.Target QSR.LocalJet Ord Ord.AxisField Ord.AxisField.Lower
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 8500000

theorem witnessW0b (w : Witness80 0) :
    ∃ (Ω : Set V) (B : Target.Field) (p ψ : Scalar) (u : Target.Field),
    Domain Ω ∧ Equilibrium Ω B p ∧ StrongQS Ω B p ψ u ∧
    ∃ (m : Mark Ω B ψ) (r : Remaining) (h : Ready u m), m.Sections u p r ∧
      FieldRows h r ∧ (∃! P, Seven h (Lead.system m.a m.b m.lam r) P) ∧
      Algebra.trdeg ℂ (intrinsic h) = 1 ∧ PoleDataW0 h ∧
      (IsAlgebraic ℂ (Third.k h) →
        ∀ (O : ValuationSubring K) (co : ConstantsIn O), Third.j h ∉ O → Principal0b h O co) := by
  obtain ⟨Ω,B,p,ψ,u,ho,he,hq,m,r,h,sec,rows,_,_,per,f,_,_,_,_,_,_,l2,_,_,_,_,_,_,sel⟩ := w
  have rank := selectedW0 h sel
  obtain ⟨P,ex⟩ := per.exists
  refine ⟨Ω,B,p,ψ,u,ho,he,hq,m,r,h,sec,rows,per,le_antisymm rank ex.bounds.1,?_,
    fun alg _ co => principal0b h r rows l2 f rank alg co⟩
  by_cases alg : IsAlgebraic ℂ (Third.k h)
  · have tj : Transcendental ℂ (Third.j h) := (orbit_free h ex.trajectory).resolve_left
      (fun nk => nk alg)
    exact .inr ⟨alg,tj,place_over_field ℂ tj,fun _ co => constantPoleW0 h r rows l2 f rank co alg⟩
  exact .inl ⟨alg,place_over_field ℂ alg,fun _ co => regularPoleW0 h r rows l2 f rank co⟩

end QSR.Integration
