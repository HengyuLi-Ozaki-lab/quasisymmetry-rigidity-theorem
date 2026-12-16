import KeyAN
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.SingleAN
open QSR.Target QSR.LocalJet Third IsLocalRing Fast First2x First2z Force2aa CubicI ShiftedAH MixedAK
open PackT PackT.U2 PackT.U2.GenI
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 650000000
set_option maxRecDepth 170000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {η : K} {co : ConstantsIn O}
variable {v t p c q e Q w n b M : ResidueField O} {s : ℂ}
variable {F : Type} [_root_.Field F]


open First2y
open ChangeI

def ScalarC (h : Ready u m) (O : ValuationSubring K) (co : ConstantsIn O) (s : ℂ)
    (n w t : ResidueField O) : Prop :=
  ∃ z : ResidueField O, Reduces O (First2x.shift h s/(X h)⁻¹) z ∧
    (41-16*n)*(19*invariant z n t w (putConstant co s/t^2)-16)=9*(n+1)

def OneC (h : Ready u m) (O : ValuationSubring K) (co : ConstantsIn O) (s : ℂ)
    (n w t : ResidueField O) : Prop :=
  ∃ v : ResidueField O, Reduces O (shiftN h s/ampN h s) v ∧
    C11 n t*v+C02 n w t (putConstant co (-s/2))=0

theorem amp_ratio (g : Tangent69 h O (X h)⁻¹)
    (face : FaceW2 h O co v t p c q e)
    (data : Null2g h O co s v t p q Q n b M) (bn : b=4*n)
    {z : ResidueField O} (hz : Reduces O (First2x.shift h s/(X h)⁻¹) z) :
    Reduces O (First2x.shift h s / First2x.amp h s) (4*n*z/t) := by
  letI : CharZero (ResidueField O) := co.characteristic
  have val := (data.factor.mul hz).div face.speed face.nt
  rw [bn] at val
  have ns : putConstant co s ≠ 0 := by
    rw [data.sign]
    exact mul_ne_zero (by norm_num) (mul_ne_zero face.nt face.nv)
  have nt := face.speed.nonzero face.nt
  have ne := g.ne
  have nn := (co.specialize s).nonzero ns
  have nz := data.nonzero
  have nk : k h ≠ 0 := inc_ne (curvature_nonzero h)
  convert val using 1
  unfold First2x.amp
  rw [eq_div_iff nt]
  simp only [div_eq_mul_inv,mul_inv_rev,inv_inv]
  ring

theorem equiv_one (g : Tangent69 h O (X h)⁻¹)
    (face : FaceW2 h O co v t p c q e)
    (data : Null2g h O co s v t p q Q n b M) (bn : b=4*n)
    (hp : p= -2) (hn : n≠0) (nw : w≠0)
    {z : ResidueField O} (hz : Reduces O (First2x.shift h s/(X h)⁻¹) z) :
    OneC h O co s n w t ↔ ScalarC h O co s n w t := by
  letI : CharZero (ResidueField O) := co.characteristic
  have rl := amp_ratio g face data bn hz
  obtain ⟨ru,_,f,_,dc⟩ := changes g face data hp bn
  have r := (rl.add dc).div ru one_ne_zero
  unfold Dstep at r
  rw [sub_div,add_sub_cancel,div_one,←div_mul_eq_div_div,←f,map_div₀,map_neg,map_ofNat] at r
  let S := putConstant co s
  have rx : Reduces O (shiftN h s/ampN h s) (4*n*z/t-64*S*n^2/t^3) := by
    convert r using 1
    unfold S
    ring
  have key := normalize n t w S z hn face.nt nw
  constructor
  · rintro ⟨j,rj,hj⟩
    rw [rj.unique rx,map_div₀,map_neg,map_ofNat] at hj
    exact ⟨z,hz,key.mp hj⟩
  · rintro ⟨j,rj,hj⟩
    rw [rj.unique hz] at hj
    refine ⟨_,rx,?_⟩
    rw [map_div₀,map_neg,map_ofNat]
    exact key.mpr hj

end QSR.Integration.Ord.AxisField.Lower.SingleAN
