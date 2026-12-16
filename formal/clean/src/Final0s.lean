import Ends0s
import Barrier0s
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.Time0s
open QSR.Target QSR.LocalJet Third IsLocalRing Fast EndW0r
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 9500000
set_option maxRecDepth 24000
set_option Elab.async false
attribute [local instance] czW1f

variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {Y : K}

theorem mass_mem (h : Ready u m) : mass h ∈ intrinsic h := by
  have low : L h 1 ≤ intrinsic h := layer_le δ _ _ (fun i _ => seeds δ _ _ i)
  exact mul_mem (pow_mem (low (first_coords h).1) 2) (low (first_coords h).2.1)

theorem alternative {n : ℕ} {g : Fin n → K}
    (gen : intrinsic h = IntermediateField.adjoin ℂ (Set.range g))
    (rank : Algebra.trdeg ℂ (intrinsic h) ≤ 1)
    (r : Remaining) (rows : FieldRows h r) (ends : EndsW0j h) :
    Alternative h := by
  by_cases nd : δ (mass h) = 0
  · exact .inl ((constant_iff _).mp nd)
  right
  by_cases fail : ∃ O : ValuationSubring K, ConstantsIn O ∧ mass h ∉ O ∧ ¬StrongEnd h O
  · exact .inl fail
  right
  by_contra no
  have lim (O : ValuationSubring K) (co : ConstantsIn O) (pole : mass h∉O) :
      EndpointW0r h r O ∧ Reduces O (traceTerm h/mass h) 0 := by
    obtain ⟨out,bad,mw⟩ : StrongEnd h O := Classical.byContradiction (fun b => fail ⟨O,co,pole,b⟩)
    exact (physical_end r rows ends co out bad mw).2
  have inside := mass_mem h
  obtain ⟨fin,zero⟩ := finite_terms gen rank inside nd no
  have extn := finite_coordinate gen rank inside (free nd)
  let A := IntermediateField.adjoin ℂ {mass h}
  let M := intrinsic h
  letI : Algebra A M := (IntermediateField.inclusion extn.1).toAlgebra
  haveI : Fits A M := ⟨fun _=>rfl⟩
  haveI : FiniteDimensional A M := finite_extension extn
  haveI : CharZero A := charZero_of_injective_algebraMap (algebraMap ℂ A).injective
  let x : M := ⟨traceTerm h,div_mem (pow_mem inside 2) (intrinsic_stable h _ inside)⟩
  have nc : -((m.a:ℂ)*(m.b:ℂ)) ≠ 0 := neg_ne_zero.mpr (by
    rw [←Complex.ofReal_mul]
    exact Complex.ofReal_ne_zero.mpr m.laws.elliptic.ne')
  exact barrier (A:=A) (M:=M) (mass h) rfl (intrinsic_stable h) inside nd x fin
    (fun O co pole => (lim O co pole).2) zero _ nc
    (fun O co pole => shift_end co (lim O co pole).1)

theorem mass_pole (r : Remaining) (rows : FieldRows h r) (ends : EndsW0j h)
    (co : ConstantsIn O) (out : k h∉O) : mass h∉O := by
  intro inside
  obtain ⟨e,one,_,sm⟩ := pole_inverse out
  have tiny : Reduces O (e:K) 0 := ⟨e,rfl,sm⟩
  have sq := tiny.pow 2
  rw [zero_pow (by decide : 2≠0)] at sq
  have zero := smulW1f sq inside
  rw [mass,←mul_assoc,←mul_pow,one,one_pow,one_mul] at zero
  rcases ends O co out with ⟨_,_,w,hw,eq⟩|⟨bad,_⟩
  · rw [hw.unique zero,zero_pow (by decide : 2≠0),←map_mul,←Complex.ofReal_mul] at eq
    exact neg_ne_zero.mpr ((map_ne_zero (putConstant co)).mpr
      (Complex.ofReal_ne_zero.mpr m.laws.elliptic.ne')) eq.symm
  · exact (physical_end r rows ends co out bad (as_member zero)).2.1.2.1 inside

def Exception (h : Ready u m) : Prop :=
  (∃ O : ValuationSubring K, ConstantsIn O ∧ mass h ∉ O ∧ ¬StrongEnd h O) ∨
  Stationary h (mass h)

end QSR.Integration.Ord.AxisField.Lower.Time0s
namespace QSR.Integration
open QSR.Target QSR.LocalJet Ord Ord.AxisField Ord.AxisField.Lower Third IsLocalRing Time0s EndW0r
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 9500000
set_option maxRecDepth 24000
set_option Elab.async false
attribute [local instance] czW1f

theorem witness_trace0s (w : Witness80 0) :
    ∃ (Ω : Set V) (B : Target.Field) (p ψ : Scalar) (u : Target.Field)
      (m : Mark Ω B ψ) (r : Remaining) (h : Ready u m),
      Domain Ω ∧ Equilibrium Ω B p ∧ StrongQS Ω B p ψ u ∧ m.Sections u p r ∧
      FieldRows h r ∧ Selected80 h 0 ∧ (∃! P, Seven h (Lead.system m.a m.b m.lam r) P) ∧
      Algebra.trdeg ℂ (intrinsic h) = 1 ∧ EndsW0j h ∧
      Transcendental ℂ (mass h) ∧ Time0s.Exception h ∧
      ∀ O : ValuationSubring K, ConstantsIn O → Third.k h∉O → X h∉O → W h∈O →
        GainsN1s h O ∧ EndpointW0r h r O := by
  obtain ⟨Ω,B,p,ψ,u,ho,he,hq,m,r,h,sec,rows,_,_,per,f,_,_,_,_,_,_,l2,_,_,_,_,_,_,sel⟩ := w
  have rank := selectedW0 h sel
  have ends := endsW0j h r rows l2 f rank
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
  obtain ⟨O,co,out⟩ := place_over_field ℂ tk
  have pole := mass_pole r rows ends co out
  have nd : δ (mass h) ≠ 0 := by
    intro hd
    obtain ⟨c,e⟩ := (constant_iff _).mp hd
    exact pole (by rw [e];exact co c)
  have sol := alternative (l2.trans f.second_tuple_layer) rank r rows ends
  have exc : Time0s.Exception h := sol.resolve_left (fun a => nd ((constant_iff _).mpr a))
  refine ⟨Ω,B,p,ψ,u,m,r,h,ho,he,hq,sec,rows,sel,per,le_antisymm rank ex.bounds.1,ends,Time0s.free nd,exc,?_⟩
  intro O co out bad mw
  have e := physical_end r rows ends co out bad mw
  exact ⟨e.1,e.2.1⟩

#print axioms QSR.Integration.witness_trace0s
end QSR.Integration
namespace QSR.Integration.Ord.AxisField.Lower.Time0s

end QSR.Integration.Ord.AxisField.Lower.Time0s
