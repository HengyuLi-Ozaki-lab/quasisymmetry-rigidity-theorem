import FinishGc
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.ShearGd
open QSR.Target QSR.LocalJet Third IsLocalRing Fast PackT FaceZ ShearGc Time0s
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 65000000
set_option maxRecDepth 65000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K}
variable {e i : K} {κ ι : ResidueField O}

noncomputable def A (h : Ready u m) : K := realInclusion m.a/(k h)^2
noncomputable def Z (h : Ready u m) (i : K) := W h+i*A h
noncomputable def Vt (h : Ready u m) (i : K) := torque h-realInclusion m.lam/2-i*(Z h i-X h)

structure Origin (h : Ready u m) (O : ValuationSubring K) (e i : K)
    (κ ι : ResidueField O) : Prop extends ShearGb.Local h O e 1 (-1) κ where
  sq : i^2= -1
  di : δ i=0
  mi : i∈intrinsic h
  ri : Reduces O i ι
  ti : Reduces O (e*torque h) (-ι)

theorem origin (r : Remaining) (rows : FieldRows h r) (g : Chart h O e κ) :
    ∃ i ι, Origin h O e i κ ι := by
  obtain ⟨y,hy,sy⟩ := ShearGc.leading r rows g
  let v := putConstant g.co Complex.I
  have vs : v^2= -1 := by rw [show v=putConstant g.co Complex.I from rfl,
    ←map_pow,Complex.I_sq,map_neg,map_one]
  have pick : ∃ j : ℂ, j^2= -1 ∧ y= -putConstant g.co j := by
    have b : (y+v)*(y-v)=0 := by linear_combination sy-vs
    rcases mul_eq_zero.mp b with p|p
    · exact ⟨Complex.I,Complex.I_sq,eq_neg_of_add_eq_zero_left p⟩
    exact ⟨-Complex.I,by rw [neg_sq,Complex.I_sq],by rw [map_neg,neg_neg];exact sub_eq_zero.mp p⟩
  obtain ⟨j,sj,hj⟩ := pick
  rw [hj] at hy
  exact ⟨algebraMap ℂ K j,putConstant g.co j,g,by rw [←map_pow,sj,map_neg,map_one],
    Derivation.map_algebraMap _ _,(intrinsic h).algebraMap_mem j,g.co.specialize j,hy⟩

theorem Origin.sqi (f : Origin h O e i κ ι) : ι^2= -1 := by
  have d := f.ri.pow 2
  rw [f.sq] at d
  exact d.unique (Reduces.one O).neg

theorem Origin.zz (f : Origin h O e i κ ι) : Reduces O (e*Z h i) (-1) := by
  have a := (f.co.specialize (m.a:ℂ)).div (f.hk.pow 2) (pow_ne_zero 2 f.nz)
  have s := smulW1f f.te (as_member (f.ri.mul a))
  rw [Z,mul_add]
  simpa only [add_zero] using f.hw.add s

theorem Origin.vv (f : Origin h O e i κ ι) : Reduces O (e*Vt h i) 0 := by
  letI : CharZero (ResidueField O) := f.co.characteristic
  have two : Reduces O 2 2 := by simpa only [map_ofNat] using f.co.specialize (2:ℂ)
  have c := smulW1f f.te (as_member ((f.co.specialize (m.lam:ℂ)).div two two_ne_zero))
  have t := (f.ti.sub c).sub (f.ri.mul (f.zz.sub f.hx))
  rw [sub_zero,sub_zero,mul_neg_one,sub_self] at t
  rw [Vt,mul_sub,mul_sub,mul_left_comm e i,mul_sub]
  exact t

theorem Origin.mv (f : Origin h O e i κ ι) : Vt h i∈intrinsic h := by
  have mk := (intrinsic_jets h 0).1
  have mw : W h∈intrinsic h := by rw [shear];exact mul_mem ((intrinsic h).algebraMap_mem _) (intrinsic_jets h 0).2
  have ma : A h∈intrinsic h := div_mem ((intrinsic h).algebraMap_mem _) (pow_mem mk 2)
  have mz : Z h i∈intrinsic h := add_mem mw (mul_mem f.mi ma)
  exact sub_mem (sub_mem (torsion_mem h) (div_mem ((intrinsic h).algebraMap_mem _)
    (by simpa only [one_add_one_eq_two] using add_mem (one_mem (intrinsic h)) (one_mem (intrinsic h)))))
      (mul_mem f.mi (sub_mem mz (xmem h)))

theorem dA (h : Ready u m) : δ (A h) = -2*X h*A h := by
  have nk : k h ≠ 0 := inc_ne (curvature_nonzero h)
  unfold A X
  rw [show realInclusion m.a=algebraMap ℂ K (m.a:ℂ) from rfl]
  rw [div_eq_mul_inv,Derivation.leibniz,smul_eq_mul,smul_eq_mul,Derivation.map_algebraMap,
    Derivation.leibniz_inv,smul_eq_mul,Derivation.leibniz_pow,smul_eq_mul,nsmul_eq_mul]
  norm_num
  field_simp
  ring

theorem Origin.dZ (f : Origin h O e i κ ι) :
    δ (Z h i) = -(Z h i)^2-q68 h-2*A h*Vt h i := by
  have law := shear_law h
  dsimp only at law
  have nk := f.hk.nonzero f.nz
  have sq := f.sq
  have q : δ (W h) = A h*realInclusion m.lam-(A h)^2-2*A h*torque h-q68 h-W h^2 := by
    unfold A torque q68
    rw [show δ (W h) = _ from eq_sub_of_add_eq (eq_sub_of_add_eq law)]
    unfold U realInclusion
    field_simp
    ring
  unfold Vt Z
  rw [map_add,Derivation.leibniz,smul_eq_mul,smul_eq_mul,dA,f.di,q]
  linear_combination -(A h)^2*sq

end QSR.Integration.Ord.AxisField.Lower.ShearGd
