import BridgeAD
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
namespace EqualAD
open FaceZ




variable {F : Type} [Field F] [Algebra ℂ F] {V : ValuationSubring F}
    {L : IntermediateField ℂ F} {D : Derivation ℂ F F} {μ t : F}


noncomputable def eqs (m : Mark Ω B Ψ) (r : Remaining) (co : ConstantsIn O)
    (w x y t d f : ResidueField O) : Prop :=
  Leading (putConstant co (m.a:ℂ)) (putConstant co (m.b:ℂ)) (putConstant co (m.lam:ℂ)) (putConstant co (r.p₂ 0:ℂ)) (putConstant co (r.p₂ 1:ℂ)) (putConstant co (r.p₂ 2:ℂ)) (putConstant co (SmallAB.co0 m r)) (putConstant co (SmallAB.co1 m r)) (putConstant co (SmallAB.co2 m r)) (putConstant co (SmallAB.co3 m r)) (putConstant co (SmallAB.co4 m r)) (putConstant co (SmallAB.co5 m r)) (putConstant co (SmallAB.co6 m r)) w x y t d f

structure ConstantEnd (h : Ready u m) (r : Remaining) (co : ConstantsIn O)
    (w x d t : ResidueField O) (Z : ℂ) : Prop where
  tr : letI : Algebra ℂ (ResidueField O) := (putConstant co).toAlgebra
       Transcendental ℂ w
  rw : Reduces O (W h) w
  dw : Reduces O (δ (W h)) (-FaceZ.constant h co-w^2)
  rx : Reduces O (X h) x
  dx : Reduces O (δ (X h)) d
  ry : Reduces O (speed h) x
  dy : Reduces O (δ (speed h)) d
  rt : Reduces O (torque h/k h) t
  nt : t≠0
  nZ : Z≠0
  rel : putConstant co Z*t^2=1
  eq : eqs m r co w x x t d d

theorem actual (r : Remaining) (rows : FieldRows h r) (tw : Transcendental ℂ (W h))
    (sel : Selected80 h 1) (prev : EndsW1o h)
    (base : ∀ z ∈ FW1g h, z∈O) (st : Reduces O (k h)⁻¹ 0) (g : TangentT1 h O)
    (co : ConstantsIn O) {t : ResidueField O}
    (rt : Reduces O (torque h/k h) t) (nt : t≠0) :
    ∃ (w x d : ResidueField O) (Z : ℂ), ConstantEnd h r co w x d t Z := by
  letI : Algebra ℂ (ResidueField O) := (putConstant co).toAlgebra
  letI : CharZero (ResidueField O) := co.characteristic
  have mw : W h ∈ O := base _ (IntermediateField.subset_adjoin ℂ _ (Set.mem_range_self (0:Fin 1)))
  have l : QSR.Integration.Ord.AxisField.L h 1 ≤ intrinsic h := layer_le δ _ _ (fun i _ => seeds δ _ _ i)
  have my : speed h ∈ O := by
    have u := g.2.2.1 _ (torsion_mem h)
    rw [one_mul] at u
    exact u
  have mY : speed h∈intrinsic h := div_mem (intrinsic_stable h _ (torsion_mem h)) (torsion_mem h)
  have mf : δ (speed h)∈O := (g.2.2.2 _ mY 1).1 my
  have md : δ (X h)∈O := (g.2.2.2 _ (l (first_coords h).2.2.2) 1).1 g.1
  obtain ⟨w,rw⟩ := datum _ mw
  obtain ⟨x,rx⟩ := datum _ g.1
  obtain ⟨d,dx⟩ := datum _ md
  obtain ⟨y,ry⟩ := datum _ my
  obtain ⟨f,dy⟩ := datum _ mf
  have tr : Transcendental ℂ w := transN1r co tw base rw
  have dw : Reduces O (δ (W h)) (-FaceZ.constant h co-w^2) := by
    obtain ⟨_,_,qs,_⟩ := prev.2 O base st
    have b := (qs.sub (rw.pow 2)).sub (cp h co)
    rw [add_sub_cancel_right,add_sub_cancel_right] at b
    convert b using 1
    ring
  have nz := (div_ne_zero_iff.mp (rt.nonzero nt)).1
  have nk : k h≠0 := inc_ne (curvature_nonzero h)
  have rf : Reduces O (δ (torque h)/k h) (t*y) := by
    convert rt.mul ry using 1
    unfold speed
    field_simp [nk,nz]
    <;> ring
  have rj : Reduces O (δ (δ (torque h))/k h) (t*(f+y^2)) := by
    convert rt.mul (dy.add (ry.pow 2)) using 1
    rw [speedRate,sub_add_cancel]
    field_simp [nk,nz]
    <;> ring
  have pre : eqs m r co w x y t d f := Equal0v.shared0v r rows g co st rw rx dx rt rf rj
  obtain ⟨e,u,Z,nZ,rel⟩ := descend sel co st g tr rw dw rx dx ry dy rt nt pre
  subst y
  subst f
  exact ⟨w,x,d,Z,tr,rw,dw,rx,dx,ry,dy,rt,nt,nZ,rel,pre⟩

end EqualAD
end QSR.Integration.Ord.AxisField.Lower
