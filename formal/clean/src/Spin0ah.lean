import Project0ah
import SourceR0ad
import SourceH0ad
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.Fiber0ah
open QSR.Target QSR.LocalJet Third IsLocalRing Fast PackT FaceZ Triple0ac ShearGd
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 240000000
set_option maxRecDepth 180000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K}
variable {s t z e i : K} {ν : ℚ} {ι : ResidueField O}


structure Rotation (h : Ready u m) (i : K) : Prop where
  sq : i^2= -1
  di : δ i=0
  mi : i∈intrinsic h

theorem Rotation.mv (f : Rotation h i) : Vt h i∈intrinsic h := by
  have mk := (intrinsic_jets h 0).1
  have mw : W h∈intrinsic h := by rw [shear];exact mul_mem ((intrinsic h).algebraMap_mem _) (intrinsic_jets h 0).2
  have ma : A h∈intrinsic h := div_mem ((intrinsic h).algebraMap_mem _) (pow_mem mk 2)
  have mz : ShearGd.Z h i∈intrinsic h := add_mem mw (mul_mem f.mi ma)
  exact sub_mem (sub_mem (torsion_mem h) (div_mem ((intrinsic h).algebraMap_mem _)
    (by simpa only [one_add_one_eq_two] using add_mem (one_mem (intrinsic h)) (one_mem (intrinsic h)))))
      (mul_mem f.mi (sub_mem mz (xmem h)))

theorem Rotation.dZ (f : Rotation h i) :
    δ (ShearGd.Z h i) = -(ShearGd.Z h i)^2-q68 h-2*A h*Vt h i := by
  have law := shear_law h
  dsimp only at law
  have nk : k h≠0 := inc_ne (curvature_nonzero h)
  have sq := f.sq
  have q : δ (W h) = A h*realInclusion m.lam-(A h)^2-2*A h*torque h-q68 h-W h^2 := by
    unfold A torque q68
    rw [show δ (W h) = _ from eq_sub_of_add_eq (eq_sub_of_add_eq law)]
    unfold U realInclusion
    field_simp
    ring
  unfold Vt ShearGd.Z
  rw [map_add,Derivation.leibniz,smul_eq_mul,smul_eq_mul,dA,f.di,q]
  linear_combination -(A h)^2*sq


end QSR.Integration.Ord.AxisField.Lower.Fiber0ah
