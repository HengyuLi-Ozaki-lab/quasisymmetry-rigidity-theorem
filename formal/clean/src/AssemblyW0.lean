import ShearW0
import RegularW0
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 9600000
set_option maxRecDepth 18000

variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable (h : Ready u m) {O : ValuationSubring K}

theorem selectedW0 (sel : Selected80 h 0) :
    Algebra.trdeg ℂ (intrinsic h) ≤ 1 := by
  simpa only [Selected80,Fast80,Mode80,show (0:Fin 7) ≠ 1 by decide,
    show (0:Fin 7) ≠ 2 by decide,show (0:Fin 7) ≠ 3 by decide,
    show (0:Fin 7) ≠ 4 by decide,show (0:Fin 7) ≠ 5 by decide,show (0:Fin 7) ≠ 6 by decide,
    eq_self,true_and,false_and,and_false,or_false,exists_false] using sel

/-- A regular pole of curvature forces decay of normalized torsion and
bounded shear with one of the two static values, without a prior shear bound. -/
theorem regularPoleW0 (r : Remaining) (rows : FieldRows h r)
    (l2 : intrinsic h = L h 2) (f : Fiber δ (k h) (j h))
    (rank : Algebra.trdeg ℂ (intrinsic h) ≤ 1) (co : ConstantsIn O)
    (out : k h ∉ O) (mx : X h ∈ O) :
    (∀ z ∈ intrinsic h, δ z / z ∈ O) ∧
    (∀ z ∈ intrinsic h, z ∈ O → Reduces O (δ z) 0) ∧
    Reduces O (U h) 0 ∧ ∃ w : ResidueField O, Reduces O (W h) w ∧
      w^2 = -(putConstant co (m.a:ℂ)*putConstant co (m.b:ℂ)) := by
  obtain ⟨e,one,_,tiny⟩ := pole_inverse out
  have sm : Reduces O (k h)⁻¹ 0 := ⟨e,eq_inv_of_mul_eq_one_left one,tiny⟩
  obtain ⟨reg,still⟩ := regularW0 h l2 f rank co out mx
  have mw := (shearRegularW0 h r rows co (as_member sm) reg).2
  have hw : Reduces O (W h) _ := Reduces.self (⟨_,mw⟩ : O)
  obtain ⟨hu,eq⟩ := boundedW0 h r rows co sm reg still hw
  exact ⟨reg,still,hu,_,hw,eq⟩

theorem constantPoleW0 (r : Remaining) (rows : FieldRows h r)
    (l2 : intrinsic h = L h 2) (f : Fiber δ (k h) (j h))
    (rank : Algebra.trdeg ℂ (intrinsic h) ≤ 1) (co : ConstantsIn O)
    (alg : IsAlgebraic ℂ (k h)) (out : j h ∉ O) :
    δ (j h) / j h ∉ O := by
  letI : CharZero K := charZero_of_injective_algebraMap (algebraMap ℂ K).injective
  intro mx
  have mj : j h ∈ intrinsic h := (intrinsic_jets h 0).2
  have bd : (1:K) * δ (j h) / j h ∈ O := by rw [one_mul]; exact mx
  have reg := (pole_clockW0 (l2.trans f.second_tuple_layer) rank co mj out bd).1
  simp only [one_mul] at reg
  haveI := IntermediateField.isAlgebraic_adjoin_simple alg.isIntegral
  have eq := IntermediateField.eq_bot_of_isAlgClosed_of_isAlgebraic
    (IntermediateField.adjoin ℂ {k h})
  have ik := inv_mem (IntermediateField.mem_adjoin_simple_self ℂ (k h))
  rw [eq] at ik
  obtain ⟨c,hc⟩ := IntermediateField.mem_bot.mp ik
  exact out (shearRegularW0 h r rows co (hc ▸ co c) reg).1

def PoleDataW0 : Prop :=
  (Transcendental ℂ (k h) ∧ (∃ O : ValuationSubring K, ConstantsIn O ∧ k h ∉ O) ∧
    ∀ (O : ValuationSubring K) (co : ConstantsIn O), k h ∉ O → X h ∈ O →
      (∀ z ∈ intrinsic h, δ z / z ∈ O) ∧
      (∀ z ∈ intrinsic h, z ∈ O → Reduces O (δ z) 0) ∧
      Reduces O (U h) 0 ∧ ∃ w : ResidueField O, Reduces O (W h) w ∧
        w^2 = -(putConstant co (m.a:ℂ)*putConstant co (m.b:ℂ))) ∨
  (IsAlgebraic ℂ (k h) ∧ Transcendental ℂ (j h) ∧
    (∃ O : ValuationSubring K, ConstantsIn O ∧ j h ∉ O) ∧
    ∀ O : ValuationSubring K, ConstantsIn O → j h ∉ O → δ (j h) / j h ∉ O)

end QSR.Integration.Ord.AxisField.Lower

namespace QSR.Integration
open QSR.Target QSR.LocalJet Ord Ord.AxisField Ord.AxisField.Lower
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 8500000

theorem witnessW0 (w : Witness80 0) :
    ∃ (Ω : Set V) (B : Target.Field) (p ψ : Scalar) (u : Target.Field),
    Domain Ω ∧ Equilibrium Ω B p ∧ StrongQS Ω B p ψ u ∧
    ∃ (m : Mark Ω B ψ) (r : Remaining) (h : Ready u m), m.Sections u p r ∧
      FieldRows h r ∧ (∃! P, Seven h (Lead.system m.a m.b m.lam r) P) ∧
      Algebra.trdeg ℂ (intrinsic h) = 1 ∧ PoleDataW0 h := by
  obtain ⟨Ω,B,p,ψ,u,ho,he,hq,m,r,h,sec,rows,_,_,per,f,_,_,_,_,_,_,l2,_,_,_,_,_,_,sel⟩ := w
  have rank := selectedW0 h sel
  obtain ⟨P,ex⟩ := per.exists
  refine ⟨Ω,B,p,ψ,u,ho,he,hq,m,r,h,sec,rows,per,le_antisymm rank ex.bounds.1,?_⟩
  by_cases alg : IsAlgebraic ℂ (Third.k h)
  · have tj : Transcendental ℂ (Third.j h) := (orbit_free h ex.trajectory).resolve_left
      (fun nk => nk alg)
    exact .inr ⟨alg,tj,place_over_field ℂ tj,fun _ co => constantPoleW0 h r rows l2 f rank co alg⟩
  exact .inl ⟨alg,place_over_field ℂ alg,fun _ co => regularPoleW0 h r rows l2 f rank co⟩

end QSR.Integration
