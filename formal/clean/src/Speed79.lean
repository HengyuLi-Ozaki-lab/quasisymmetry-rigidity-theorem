import Noexp79
import Pairs79
import Gram79
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 6500000
set_option maxRecDepth 12000

variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable (h : Ready u m) (r : Remaining) {O : ValuationSubring K} {η : K}

theorem speed79 (rank : Algebra.trdeg ℂ (intrinsic h) = 3)
    (co : ConstantsIn O) (st : Reduces O (k h)⁻¹ 0) (g : Tangent69 h O η)
    {w x d y p f q l : ResidueField O}
    (tw : letI : Algebra ℂ (ResidueField O) := (putConstant co).toAlgebra
      Transcendental ℂ w)
    (dw : Pair74 h O η 1 w 0) (u : Pair74 h O η 1 x d) (v : Pair74 h O η 1 y p)
    (du : Pair74 h O η 1 d (f+l*d)) (dv : Pair74 h O η 1 p (q+l*p))
    (e : x*f+y*q+d^2+p^2=0)
    (gr : 4*(x*d+y*p)*(d*f+p*q)=(y*f-x*q)^2)
    (na : x^2+y^2 ≠ 0) : y*f-x*q = 0 := by
  letI : CharZero (ResidueField O) := co.characteristic
  by_contra nh
  let L := x*d+y*p
  let C := y*d-x*p
  let H := y*f-x*q
  let A := x^2+y^2
  have nl : L ≠ 0 := by
    intro z
    change 4*L*_ = _ at gr
    rw [z,mul_zero,zero_mul] at gr
    exact pow_ne_zero 2 nh gr.symm
  let i := (A*H-2*L*C)/(2*L^2)
  have ni : i^2 = -1 := by
    unfold i A L C H
    rw [div_pow,square79 e gr]
    change -4*L^4 / (2*L^2)^2 = -1
    field_simp
    ring
  have e' : A*H-2*L*C = 2*L^2*i := (mul_div_cancel₀ _ (mul_ne_zero
    (by norm_num : (2:ResidueField O) ≠ 0) (pow_ne_zero _ nl))).symm
  obtain ⟨nz,eq⟩ := pair_equation79 ni e' nl na
  have di : Pair74 h O η 1 i 0 := rootPair79 co ni
  have dz : Pair74 h O η 1 (x+i*y) ((-i*H/(2*L))*(x+i*y)) := by
    have a := u.add (di.times v)
    rw [mul_zero,add_zero,eq] at a
    exact a
  obtain ⟨r,s⟩ := rates79 u v du dv e
  change Pair74 h O η 1 L (l*L) at r
  change Pair74 h O η 1 C (H+l*C) at s
  have dt : Pair74 h O η 1 (-i*C/(2*L)) (-i*H/(2*L)) := by
    have a := r.num 2
    rw [Nat.cast_ofNat] at a
    convert divPair79 ((negPair74 di).times s) a (mul_ne_zero (by norm_num) nl) using 1
    field_simp
    ring
  have nin : i ≠ 0 := by
    intro z
    rw [z] at ni
    norm_num at ni
  exact noexp79 h rank co st g tw dw dt dz
    (div_ne_zero (mul_ne_zero (neg_ne_zero.mpr nin) nh) (mul_ne_zero (by norm_num) nl)) nz

end QSR.Integration.Ord.AxisField.Lower
