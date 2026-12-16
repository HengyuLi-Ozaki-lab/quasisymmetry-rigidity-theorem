import ClassifyAE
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
namespace ConstAE
open FaceZ





open SmallAB EqualAD
variable {w x d t : ResidueField O} {Z α : ℂ} {co : ConstantsIn O} {r : Remaining}

noncomputable def accel (m : Mark Ω B Ψ) (co : ConstantsIn O) (α : ℂ) (w : ResidueField O) :=
  2*putConstant co α*w*(putConstant co (cst m)+w^2)

theorem next (g : TangentT1 h O) (h0 : ConstantEnd h r co w x d t Z)
    (p : Outcome m r co w x d Z α) {v : K} (mv : v∈intrinsic h) (rv : Reduces O v d) :
    Reduces O (δ v) (accel m co α w) := by
  letI : Algebra ℂ (ResidueField O) := (putConstant co).toAlgebra
  letI : CharZero (ResidueField O) := co.characteristic
  have l : QSR.Integration.Ord.AxisField.L h 1 ≤ intrinsic h := layer_le δ _ _ (fun i _ => seeds δ _ _ i)
  have const (z : ℂ) : DiffPair68 (intrinsic h) δ O (putConstant co z) 0 :=
    ⟨_,(intrinsic h).algebraMap_mem z,co.specialize z,by rw [Derivation.map_algebraMap];exact Reduces.zero O⟩
  have reg : ∀ z∈intrinsic h, δ z/z∈O := fun z hz => by
    simpa only [one_mul] using g.2.2.1 z hz
  have hw : DiffPair68 (intrinsic h) δ O w (-putConstant co (cst m)-w^2) :=
    ⟨_,l (first_coords h).2.1,h0.rw,h0.dw⟩
  have md : δ v∈O := (g.2.2.2 _ mv 1).1 (as_member rv)
  obtain ⟨f,rf⟩ := datum _ md
  have hv : DiffPair68 (intrinsic h) δ O d f := ⟨_,mv,rv,rf⟩
  have a := (hv.sub ((const α).neg.mul ((const (cst m)).add hw.square))).vanish reg
    (sub_eq_zero.mpr p.hd)
  convert rf using 1
  unfold accel
  linear_combination -a

theorem torqueJets (g : TangentT1 h O) (h0 : ConstantEnd h r co w x d t Z)
    (p : Outcome m r co w x d Z α) :
    let f := accel m co α w
    Reduces O (δ (δ (X h))) f ∧
    Reduces O (δ (torque h)/k h) (t*x) ∧
    Reduces O (δ (δ (torque h))/k h) (t*(d+x^2)) ∧
    Reduces O (δ (δ (δ (torque h)))/k h) (t*(f+3*x*d+x^3)) := by
  have l : QSR.Integration.Ord.AxisField.L h 1 ≤ intrinsic h := layer_le δ _ _ (fun i _ => seeds δ _ _ i)
  have mY : speed h∈intrinsic h := div_mem (intrinsic_stable h _ (torsion_mem h)) (torsion_mem h)
  have dX := next g h0 p (intrinsic_stable h _ (l (first_coords h).2.2.2)) h0.dx
  have dY := next g h0 p (intrinsic_stable h _ mY) h0.dy
  have nk : k h≠0 := inc_ne (curvature_nonzero h)
  have nt := (div_ne_zero_iff.mp (h0.rt.nonzero h0.nt)).1
  have e : δ (torque h)=speed h*torque h := (div_mul_cancel₀ _ nt).symm
  have f : δ (δ (torque h))=(δ (speed h)+speed h^2)*torque h := by
    rw [speedRate,sub_add_cancel,div_mul_cancel₀ _ nt]
  have j : δ (δ (δ (torque h)))=(δ (δ (speed h))+3*speed h*δ (speed h)+speed h^3)*torque h := by
    rw [f,Derivation.leibniz,smul_eq_mul,smul_eq_mul,e,map_add,pow_two,Derivation.leibniz δ (speed h),smul_eq_mul]
    ring
  refine ⟨dX,?_,?_,?_⟩
  · convert h0.rt.mul h0.ry using 1
    rw [e]
    ring
  · convert h0.rt.mul (h0.dy.add (h0.ry.pow 2)) using 1
    rw [f]
    ring
  · have z := h0.rt.mul ((dY.add (((num O 3).mul h0.ry).mul h0.dy)).add (h0.ry.pow 3))
    simp only [Nat.cast_ofNat] at z
    convert z using 1
    rw [j]
    ring

end ConstAE
end QSR.Integration.Ord.AxisField.Lower
