import ScaleAH
import PartAH
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.ShiftedAH
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack First2x First2z Force2aa
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 150000000
set_option maxRecDepth 110000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {η : K} {co : ConstantsIn O}
variable {v t p c q e Q w n b M : ResidueField O} {s : ℂ}

open CubicI
variable {a b r z x y N : K} {A U C L₀ J : ResidueField O}


theorem lift (co : ConstantsIn O) (g : Tangent69 h O η)
    (rz : Reduces O z n) (nn : n≠0) (dz : Pair74 h O η 1 n (n*(2-n)))
    (dt : Pair74 h O η 1 t (4*t))
    (dw : Pair74 h O η 1 w 0) (dl : Pair74 h O η 1 L₀ (-8*L₀))
    (dj : Pair74 h O η 1 J 0) (pe : Pair74 h O η N 1 2)
    (rr : Reduces O r 0) (ra : Reduces O a 0) (rb : Reduces O b 0)
    (ma : a∈intrinsic h) (mb : b∈intrinsic h) (mr : r∈intrinsic h)
    (ha : Reduces O (N*(η*δ a-adot z r a b)) (6*n*(-mu n t w L₀/(4*n^2))))
    (hb : Reduces O (N*(4*(η*δ b)-bdot z r a b)) (qu n t+48*n*(-mu n t w L₀/(4*n^2))))
    (hc : Reduces O (N*(η*δ (r^3)-cdot z r a)) 0)
    (eq : Reduces O (N*obs z r a b) (bu n t w L₀ J))
    (sa : Reduces O (N*a) A) (sb : Reduces O (N*b) U) (sc : Reduces O (N*r^3) C) :
    A=ax n t w L₀ J ∧ U=ay n t w L₀ J ∧ C=0 := by
  letI : CharZero (ResidueField O) := co.characteristic
  have qa := ha.add (adot_read rz rr ra rb sa sb sc)
  have qb := hb.add (bdot_read rz rr ra rb sa sb sc)
  have qc := hc.add (cdot_read rz rr ra rb sa sb sc)
  rw [mul_sub,sub_add_cancel] at qa qb qc
  rw [zero_add] at qc
  have L := (obs_read rz rr ra rb sa sb sc).unique eq
  obtain ⟨px,py,pl⟩ := part co nn dz dt dw dl dj pe
  have pa := (show Pair74 h O η N A _ from
    ⟨a,ma,sa,by rw [mul_assoc];exact qa⟩).add (negPair74 px)
  have four : Reduces O 4 4 := by simpa only [map_ofNat] using co.specialize (4:ℂ)
  have q := qb.div four (by norm_num)
  rw [mul_left_comm N (4:K),mul_div_cancel_left₀ _ (show (4:K)≠0 by norm_num)] at q
  have pb := (show Pair74 h O η N U _ from
    ⟨b,mb,sb,by rw [mul_assoc];exact q⟩).add (negPair74 py)
  suffices A-ax n t w L₀ J=0 ∧ U-ay n t w L₀ J=0 ∧ C=0 from
    ⟨sub_eq_zero.mp this.1,sub_eq_zero.mp this.2.1,this.2.2⟩
  apply determinant g co nn dz (N:=N) _ _ ⟨r^3,pow_mem mr _,sc,by rw [mul_assoc];exact qc⟩
  · linear_combination L - pl
  · convert pa using 1 <;> ring
  · convert pb using 1 <;> ring

end QSR.Integration.Ord.AxisField.Lower.ShiftedAH
