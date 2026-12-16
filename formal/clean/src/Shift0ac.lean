import Actual0ac
import ShiftGd
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.Triple0ac
open QSR.Target QSR.LocalJet Third IsLocalRing Fast PackT FaceZ Faint0ab
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 240000000
set_option maxRecDepth 180000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K}
variable {s t z e V Z : K} {ν : ℚ}
open ShearGd
variable {i : K} {ι : ResidueField O}

structure Weak (h : Ready u m) (O : ValuationSubring K) (e i : K)
    (ν : ℚ) (ι : ResidueField O) : Prop extends Place h O e ν where
  sq : i^2= -1
  di : δ i=0
  mi : i∈intrinsic h
  ri : Reduces O i ι
  ti : Reduces O (e*torque h) (-(1-ν)*ι)

theorem write (r : Remaining) (rows : FieldRows h r) (g : Place h O e ν) :
    ∃ i ι, Weak h O e i ν ι := by
  letI : CharZero (ResidueField O) := g.co.characteristic
  obtain ⟨y,hy,sy⟩ := top r rows g
  let v := putConstant g.co Complex.I
  have vs : v^2= -1 := by rw [show v=putConstant g.co Complex.I from rfl,
    ←map_pow,Complex.I_sq,map_neg,map_one]
  have pick : ∃ j : ℂ, j^2= -1 ∧ y= -(1-ν)*putConstant g.co j := by
    have b : (y+(1-ν)*v)*(y-(1-ν)*v)=0 := by linear_combination sy-(1-ν)^2*vs
    rcases mul_eq_zero.mp b with p|p
    · refine ⟨Complex.I,Complex.I_sq,?_⟩
      rw [neg_mul]
      exact eq_neg_of_add_eq_zero_left p
    exact ⟨-Complex.I,by rw [neg_sq,Complex.I_sq],by rw [map_neg,neg_mul_neg];exact sub_eq_zero.mp p⟩
  obtain ⟨j,sj,hj⟩ := pick
  rw [hj] at hy
  exact ⟨algebraMap ℂ K j,putConstant g.co j,g,by rw [←map_pow,sj,map_neg,map_one],
    Derivation.map_algebraMap _ _,(intrinsic h).algebraMap_mem j,g.co.specialize j,hy⟩

theorem Weak.sqi (f : Weak h O e i ν ι) : ι^2= -1 := by
  have d := f.ri.pow 2
  rw [f.sq] at d
  exact d.unique (Reduces.one O).neg

theorem Weak.zz (f : Weak h O e i ν ι) : Reduces O (e*ShearGd.Z h i) (-1) := by
  have ti : Reduces O (e*(i*A h)) 0 := by
    convert smulW1f f.se (as_member (f.ri.mul (f.co.specialize (m.a:ℂ)))) using 1
    change e*(i*(realInclusion m.a/k h^2))=e*(k h)⁻¹^2*(i*realInclusion m.a)
    rw [div_eq_mul_inv,inv_pow]
    ring
  rw [ShearGd.Z,mul_add]
  simpa only [add_zero] using f.hw.add ti

theorem Weak.vv (f : Weak h O e i ν ι) : Reduces O (e*Vt h i) 0 := by
  letI : CharZero (ResidueField O) := f.co.characteristic
  have two : Reduces O 2 2 := by simpa only [map_ofNat] using f.co.specialize (2:ℂ)
  have c := smulW1f f.te (as_member ((f.co.specialize (m.lam:ℂ)).div two two_ne_zero))
  have t := (f.ti.sub c).sub (f.ri.mul (f.zz.sub f.hx))
  rw [Vt,mul_sub,mul_sub,mul_left_comm e i,mul_sub]
  convert t using 1
  ring
theorem Weak.mv (f : Weak h O e i ν ι) : Vt h i∈intrinsic h := by
  have mk := (intrinsic_jets h 0).1
  have mw : W h∈intrinsic h := by rw [shear];exact mul_mem ((intrinsic h).algebraMap_mem _) (intrinsic_jets h 0).2
  have ma : A h∈intrinsic h := div_mem ((intrinsic h).algebraMap_mem _) (pow_mem mk 2)
  have mz : ShearGd.Z h i∈intrinsic h := add_mem mw (mul_mem f.mi ma)
  exact sub_mem (sub_mem (torsion_mem h) (div_mem ((intrinsic h).algebraMap_mem _)
    (by simpa only [one_add_one_eq_two] using add_mem (one_mem (intrinsic h)) (one_mem (intrinsic h)))))
      (mul_mem f.mi (sub_mem mz (xmem h)))

theorem Weak.dZ (f : Weak h O e i ν ι) :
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

end QSR.Integration.Ord.AxisField.Lower.Triple0ac
