import Quartic2h
import MapVelocity2h
import MoveC2h
import DataH2h
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 90000000
set_option maxRecDepth 85000

variable {F : Type} [Field F] {p t m e : F}

theorem clear2h (f : obs2h p t m e=0) :
    den2h p t m*e+free2h p t m=0 := by
  unfold den2h free2h
  unfold obs2h at f
  linear_combination f

theorem den_ne2h (f : obs2h p t m e=0) (n : H2h p t≠0) : den2h p t m≠0 := by
  intro z
  have w := clear2h f
  rw [z,zero_mul,zero_add] at w
  apply n
  unfold den2h at z
  unfold free2h at w
  unfold H2h
  linear_combination -(2*p-t+4)^2*w +
    ((2*p-t+4)*((t-p-2)*m+(2*p^2-10*p+2*t+8)) -
      (t-p-2)*(-2*p^2-p*t+16*p-32))*z

theorem dependence2h [Algebra ℂ F] (f : obs2h p t m e=0)
    (d : first2h p t m e=0) (dd : second2h p t m e=0) :
    ¬ AlgebraicIndependent ℂ ![p,t] := by
  intro ind
  obtain ⟨W,lo,w⟩ := place_center ind (fun _ => 1)
  change ConstantsIn W at lo
  have hp : Reduces W p 1 := by
    rw [← map_one (putConstant lo)]
    exact lo.shift (w 0)
  have ht : Reduces W t 1 := by
    rw [← map_one (putConstant lo)]
    exact lo.shift (w 1)
  letI : CharZero (ResidueField W) := lo.characteristic
  have mm : m ∈ W := by
    by_contra out
    have nm : m≠0 := by intro eq;exact out (eq.symm ▸ W.zero_mem)
    obtain ⟨a,one,_,sm⟩ := pole_inverse out
    have hi : Reduces W m⁻¹ 0 := ⟨a,eq_inv_of_mul_eq_one_left one,sm⟩
    have bad := movrev2h hp ht hi
    rw [rev_eq2h nm (quartic_eq2h f d)] at bad
    have eq := bad.unique (Reduces.zero W)
    unfold rev2h at eq
    rw [mul_zero,add_zero,zero_pow (by decide : 2≠0),mul_zero,add_zero,
      zero_pow (by decide : 3≠0),mul_zero,add_zero,
      zero_pow (by decide : 4≠0),mul_zero,add_zero] at eq
    norm_num [C2h] at eq
  obtain ⟨M,hm⟩ : ∃ M, Reduces W m M := ⟨_,Reduces.self (⟨_,mm⟩ : W)⟩
  have hd := movden2h hp ht hm
  have hf := movfree2h hp ht hm
  have n : den2h 1 1 M≠0 := by
    intro z
    have vm : M=19/5 := by
      unfold den2h at z
      linear_combination z/5
    subst M
    have n0 : (19/5:ResidueField W)≠0 := by norm_num
    have r := movrev2h hp ht (hm.inv n0)
    rw [rev_eq2h (hm.nonzero n0) (quartic_eq2h f d)] at r
    have eq := r.unique (Reduces.zero W)
    norm_num [rev2h,C2h,q0_2h,q1_2h,q2_2h,q3_2h] at eq
  have he := hf.neg.div hd n
  rw [show -free2h p t m / den2h p t m=e by
    apply (div_eq_iff (hd.nonzero n)).mpr
    linear_combination -clear2h f] at he
  have zf := movobsC2h hp ht hm he
  have zd := movfirst2h hp ht hm he
  have zdd := movsecond2h hp ht hm he
  rw [f] at zf
  rw [d] at zd
  rw [dd] at zdd
  exact independent_bad2h (zf.unique (Reduces.zero W)) (zd.unique (Reduces.zero W))
    (zdd.unique (Reduces.zero W))

end QSR.Integration.Ord.AxisField.Lower
