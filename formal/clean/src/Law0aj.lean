import Final0ai
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.Double0aj
open QSR.Target QSR.LocalJet Third IsLocalRing Fast PackT FaceZ Triple0ac ShearGd Cone0ag Fiber0ah
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 260000000
set_option maxRecDepth 170000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K}
variable {s t z e i : K} {ν : ℚ} {ι : ResidueField O}

noncomputable def Z₂ (h : Ready u m) (i : K) := ShearGd.Z h i-2*i*A h
noncomputable def N (h : Ready u m) (i : K) := -(i*Vt h i)
noncomputable def P (h : Ready u m) (i : K) := 2*X h-ShearGd.Z h i-Z₂ h i-N h i

theorem lawX (h : Ready u m) (i : K) :
    X h=(P h i+N h i+ShearGd.Z h i+Z₂ h i)/2 := by
  unfold P;ring
theorem lawN (rot : Rotation h i) : Vt h i=i*N h i := by
  unfold N
  linear_combination Vt h i * rot.sq
theorem lawZ (rot : Rotation h i) :
    δ (ShearGd.Z h i)= -(ShearGd.Z h i)^2-q68 h-(ShearGd.Z h i-Z₂ h i)*N h i := by
  rw [rot.dZ,lawN rot]
  unfold Z₂
  ring
theorem lawW (rot : Rotation h i) :
    δ (Z₂ h i)= -(Z₂ h i)^2-q68 h+(ShearGd.Z h i-Z₂ h i)*P h i := by
  unfold P Z₂
  rw [map_sub,lawZ rot,Derivation.leibniz,Derivation.leibniz,rot.di,dA]
  simp only [smul_eq_mul,show δ 2=0 by simpa only [Nat.cast_ofNat] using Derivation.map_natCast δ 2,zero_mul]
  unfold Z₂
  ring

theorem memW (rot : Rotation h i) : Z₂ h i∈intrinsic h :=
  sub_mem rot.mz (mul_mem (mul_mem
    (by simpa only [one_add_one_eq_two] using add_mem (one_mem (intrinsic h)) (one_mem (intrinsic h))) rot.mi)
    (div_mem ((intrinsic h).algebraMap_mem _) (pow_mem (intrinsic_jets h 0).1 _)))
theorem memN (rot : Rotation h i) : N h i∈intrinsic h := neg_mem (mul_mem rot.mi rot.mv)
theorem memP (rot : Rotation h i) : P h i∈intrinsic h :=
  sub_mem (sub_mem (sub_mem (mul_mem
    (by simpa only [one_add_one_eq_two] using add_mem (one_mem (intrinsic h)) (one_mem (intrinsic h)))
    (ShearGc.xmem h)) rot.mz) (memW rot)) (memN rot)

theorem Njets (rot : Rotation h i) (j : ℕ) :
    δ^[j] (Vt h i)=i*δ^[j] (N h i) := by
  induction j with
  | zero => exact lawN rot
  | succ j ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply',ih,
      Derivation.leibniz,rot.di,smul_eq_mul,smul_eq_mul,mul_zero,add_zero]

noncomputable def tag (h : Ready u m) (r : Remaining) (i : K) (j : ℕ) : K :=
  if j=0 then 1 else if j=1 then Z₂ h i else if 2≤j ∧ j≤16 then shifted h r i j else
    if j=41 then ShearGd.Z h i else if 42≤j ∧ j<52 then δ^[j-42] (P h i) else
    if 52≤j ∧ j<62 then δ^[j-52] (N h i) else 0

noncomputable def aux (h : Ready u m) (r : Remaining) (i : K) (j : ℕ) : K :=
  if j=0 then k h else tag h r i j

theorem tag_ne (h : Ready u m) (r : Remaining) (i : K) : basis (tag h r i)≠0 :=
  mul_ne_zero one_ne_zero ((map_ne_zero realInclusion).mpr m.a_ne)

theorem aux_ne (h : Ready u m) (r : Remaining) (i : K) : basis (aux h r i)≠0 :=
  basis_ne h r

end QSR.Integration.Ord.AxisField.Lower.Double0aj
