import SolveAF
import FinalAC
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast PackT
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 720000000
set_option maxRecDepth 200000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {e : K}
namespace LastAF
open FaceZ





open EqualAD ConstAE SmallAB

theorem noEqual (r : Remaining) (rows : FieldRows h r)
    (st : Reduces O (k h)⁻¹ 0) (g : TangentT1 h O)
    {co : ConstantsIn O} {w x d t : ResidueField O}
    (h0 : ConstantEnd h r co w x d t (-1)) (p : Outcome m r co w x d (-1) (2/3)) :
    False := by
  obtain ⟨ρ,A,Bv,C,L,ν,D,E,f⟩ := frame g st h0 p
  obtain ⟨u0,u1,u2,v0,v1,v2,z⟩ := necessary r rows g st h0 p f
  have l : QSR.Integration.Ord.AxisField.L h 1 ≤ intrinsic h := layer_le δ _ _ (fun i _ => seeds δ _ _ i)
  have hw : DiffPair68 (intrinsic h) δ O w (-putConstant co (cst m)-w^2) :=
    ⟨_,l (first_coords h).2.1,h0.rw,h0.dw⟩
  have na := Complex.ofReal_ne_zero.mpr m.a_ne
  have nb : (m.b:ℂ)≠0 := Complex.ofReal_ne_zero.mpr (right_ne_zero_of_mul m.laws.elliptic.ne')
  have nc : cst m≠0 := mul_ne_zero na nb
  have nr : 4*(6*(m.a:ℂ)-cst m*m.lam/3)+3*cst m*(4*(m.lam:ℂ)/9)≠0 := by
    convert mul_ne_zero (show (24:ℂ)≠0 by norm_num) na using 1
    ring
  exact impossible co g f hw h0.tr nc nr z

theorem small (r : Remaining) (rows : FieldRows h r) (tw : Transcendental ℂ (W h))
    (sel : Selected80 h 1) (prev : EndsW1o h) (base : ∀ z ∈ FW1g h, z∈O)
    (st : Reduces O (k h)⁻¹ 0) (g : LiftAA.Bounded h r O) :
    Reduces O (torque h/k h) 0 := by
  have co : ConstantsIn O := fun z => base _ ((FW1g h).algebraMap_mem z)
  obtain ⟨t,rt⟩ := datum _ g.2
  by_cases nt : t=0
  · rwa [nt] at rt
  obtain ⟨w,x,d,h0,p⟩ := ConstAE.actual r rows tw sel prev base st g.1.1 co rt nt
  exact (noEqual r rows st g.1.1 h0 p).elim

theorem integral (r : Remaining) (rows : FieldRows h r) (tw : Transcendental ℂ (W h))
    (sel : Selected80 h 1) (fin : CurvatureTwo h) (prev : EndsW1o h) (base : ∀ z ∈ FW1g h, z∈O)
    (st : Reduces O (k h)⁻¹ 0) (g : LiftAA.Bounded h r O) : torque h∈O :=
  SmallAC.noSlow r rows tw sel fin prev base st g.1.1 (small r rows tw sel prev base st g)

end LastAF
end QSR.Integration.Ord.AxisField.Lower
