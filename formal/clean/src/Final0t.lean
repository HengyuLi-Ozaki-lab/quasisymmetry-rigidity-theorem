import Fiber0t
import Barrier0t
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.Time0t
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack Time0s EndW0r
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 80000000
set_option maxRecDepth 85000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K}


def Barrier (h : Ready u m) (r : Remaining) : Prop :=
  (∃ P : ValuationSubring K, ConstantsIn P ∧ mass h ∉ P ∧ ¬StrongEnd h P ∧ ¬NegativeEnd h P ∧
    (k h∈P → W h∉P ∧ δ (mass h)/mass h∉P)) ∨
  ∃ (O : ValuationSubring K) (co : ConstantsIn O) (c : ℂ),
    Reduces O (mass h - algebraMap ℂ K c) 0 ∧ δ (mass h)/(mass h-algebraMap ℂ K c)∈O ∧
    (∀ z∈intrinsic h, δ z/z∈O) ∧ (∀ z∈intrinsic h, z∈O → Reduces O (δ z) 0) ∧
    Shape h r O co (putConstant co c)

theorem Barrier.weaken {r : Remaining} (b : Barrier h r) : SignedException h := by
  rcases b with ⟨P,co,out,g,t,_⟩|⟨O,co,c,s,m,reg,still,_⟩
  · exact .inl ⟨P,co,out,g,t⟩
  · exact .inr ⟨O,co,c,s,m,reg,still⟩

theorem generator (h : Ready u m) (closed : intrinsic h = L h 3) :
    ∃ g : Fin 8 → K, intrinsic h = IntermediateField.adjoin ℂ (Set.range g) := by
  let g : Fin 8 → K := ![k h,j h,δ (k h),δ (j h),δ (δ (k h)),δ (δ (j h)),δ (δ (δ (k h))),δ (δ (δ (j h)))]
  refine ⟨g,closed.trans ?_⟩
  change IntermediateField.adjoin ℂ (finiteJets δ (k h) (j h) 3) = _
  congr 1
  ext z
  constructor
  · rintro ⟨n,hn,eq⟩
    interval_cases n
    · rcases eq with rfl|rfl
      · exact ⟨0,rfl⟩
      exact ⟨1,rfl⟩
    · rcases eq with rfl|rfl
      · exact ⟨2,rfl⟩
      exact ⟨3,rfl⟩
    · rcases eq with rfl|rfl
      · exact ⟨4,rfl⟩
      exact ⟨5,rfl⟩
    · rcases eq with rfl|rfl
      · exact ⟨6,rfl⟩
      exact ⟨7,rfl⟩
  rintro ⟨i,rfl⟩
  fin_cases i
  · exact ⟨0,by decide,.inl rfl⟩
  · exact ⟨0,by decide,.inr rfl⟩
  · exact ⟨1,by decide,.inl rfl⟩
  · exact ⟨1,by decide,.inr rfl⟩
  · exact ⟨2,by decide,.inl rfl⟩
  · exact ⟨2,by decide,.inr rfl⟩
  · exact ⟨3,by decide,.inl rfl⟩
  · exact ⟨3,by decide,.inr rfl⟩

theorem barrier (r : Remaining) (rows : FieldRows h r) (ends : EndsW0j h)
    (closed : intrinsic h = L h 3) (rank : Algebra.trdeg ℂ (intrinsic h) = 1)
    (ty : Transcendental ℂ (mass h)) (b : SignedException h) : Barrier h r := by
  rcases b with ⟨P,co,out,g,t⟩|⟨O,co,c,s,m,reg,still⟩
  · obtain ⟨g₀,hg⟩ := generator h closed
    exact .inl ⟨P,co,out,g,t,fun ik=>⟨fun iw=>out (P.toSubring.mul_mem (P.pow_mem ik 2) iw),
      mass_clock hg rank.le r rows co out ik⟩⟩
  have hy := co.shift s
  have ik : k h ∈ O := Classical.byContradiction (fun bad =>
    mass_pole r rows ends co bad (as_member hy))
  exact .inr ⟨O,co,c,s,m,reg,still,shape r rows co reg still ty hy ik⟩

end QSR.Integration.Ord.AxisField.Lower.Time0t

namespace QSR.Integration
open QSR.Target QSR.LocalJet Ord Ord.AxisField Ord.AxisField.Lower Third IsLocalRing Time0s Time0t EndW0r
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 9500000
set_option maxRecDepth 24000
attribute [local instance] czW1f

theorem witness_fiber0t (w : Witness80 0) :
    ∃ (Ω : Set V) (B : Target.Field) (p ψ : Scalar) (u : Target.Field)
      (m : Mark Ω B ψ) (r : Remaining) (h : Ready u m),
      Domain Ω ∧ Equilibrium Ω B p ∧ StrongQS Ω B p ψ u ∧ m.Sections u p r ∧
      FieldRows h r ∧ Selected80 h 0 ∧ (∃! P, Seven h (Lead.system m.a m.b m.lam r) P) ∧
      Algebra.trdeg ℂ (intrinsic h) = 1 ∧ EndsW0j h ∧
      Transcendental ℂ (mass h) ∧ Time0t.Barrier h r ∧
      PoleDataW0 h ∧ Transcendental ℂ (Third.k h) ∧ Transcendental ℂ (W h) ∧ Bounded0i h ∧
      ∀ O : ValuationSubring K, ConstantsIn O → Third.k h∉O → X h∉O → W h∈O →
        GainsN1s h O ∧ EndpointW0r h r O := by
  obtain ⟨Ω,B,p,ψ,u,m,r,h,dom,mag,qs,sec,rows,sel,per,rank,ends,ty,exc,old⟩ := witness_signs0s w
  obtain ⟨P,ex⟩ := per.exists
  exact ⟨Ω,B,p,ψ,u,m,r,h,dom,mag,qs,sec,rows,sel,per,rank,ends,ty,
    Time0t.barrier r rows ends ex.closed rank ty exc,old⟩
end QSR.Integration
