import FieldR1D
import FieldJ1D
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.Bounded1
open QSR.Target QSR.LocalJet Third IsLocalRing Fast PackT SmallAB FaceZ
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 640000000
set_option maxRecDepth 148000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {co : ConstantsIn O}

open SmallAC

variable {r : Remaining} {w t f jv : ResidueField O}
theorem radialRead (r : Remaining) (co : ConstantsIn O)
    (rw : Reduces O (W h) w) (rt : Reduces O (torque h) t)
    (rf : Reduces O (δ (torque h)) f) :
    Reduces O (radial (algebraMap ℂ K) m r (W h) (torque h) (δ (torque h)))
      (radial (putConstant co) m r w t f) := by
  let a := co.specialize (m.a:ℂ)
  let c := co.specialize (cst m)
  let D := co.specialize (moment m r)
  let F := co.specialize (force m r)
  let l := co.specialize (m.lam:ℂ)
  have q := (rw.pow 2).add c
  have n := (map_ne_zero (putConstant co)).mpr (nc m)
  have b := (c.mul (rt.pow 2)).add ((((num O 6).mul rw).mul rf).mul rt)
  have v := b.add (((((num O 4).mul F).mul q).sub (c.mul l)).mul rt)
  have v := (v.add ((num O 4).mul (rf.pow 2))).sub ((((num O 3).mul l).mul rf).mul rw)
  have v := (v.sub ((((num O 2).mul F).mul l).mul q)).add (a.mul l)
  have v := v.sub ((a.mul D).div c n)
  simp only [Nat.cast_ofNat] at v
  exact v

theorem adjRead (r : Remaining) (co : ConstantsIn O)
    (rw : Reduces O (W h) w) (rt : Reduces O (torque h) t)
    (rf : Reduces O (δ (torque h)) f) :
    Reduces O (adjoint (algebraMap ℂ K) m r (W h) (torque h) (δ (torque h)))
      (adjoint (putConstant co) m r w t f) := by
  let c := co.specialize (cst m)
  let D := co.specialize (moment m r)
  let F := co.specialize (force m r)
  let l := co.specialize (m.lam:ℂ)
  have q := (rw.pow 2).add c
  have n := (map_ne_zero (putConstant co)).mpr (nc m)
  have z := (num O 2).mul D
  have b := ((((num O 2).mul c).sub (rw.pow 2)).mul (rt.pow 2)).sub
    ((((num O 8).mul rw).mul rf).mul rt)
  have v := b.add ((((num O 3).mul F).mul q).mul rt)
  have v := v.add (((((num O 4).neg.mul c).mul l).add z).mul rt)
  have v := v.add (((((((num O 12).mul c).mul l).sub ((num O 7).mul D)).mul rf).mul rw).div c n)
  have v := v.sub (((F.mul ((c.neg.mul l).add z)).mul (rw.pow 2)).div c n)
  have v := v.add (co.specialize (offset m r))
  simp only [Nat.cast_ofNat] at v
  exact v

def correction (h : Ready u m) : K := k h^2*(X h-W h)

theorem inCorr (h : Ready u m) : correction h∈intrinsic h :=
  mul_mem (pow_mem (show k h∈intrinsic h from (intrinsic_jets h 0).1) 2)
    (sub_mem (inX h) (inW h))

theorem correctionRead (rows : FieldRows h r) (s : Solo m r) (g : Good h O r) (v : Late h O r)
    (co : ConstantsIn O) (rw : Reduces O (W h) w) (rt : Reduces O (torque h) t)
    (rf : Reduces O (δ (torque h)) f) (nw : w≠0) :
    Reduces O (correction h) (adjoint (putConstant co) m r w t f / w) := by
  have hs := v.v6
  unfold Small at hs
  rw [readtag6] at hs
  have b := (fromJ r rows s g v).sub (adjRead r co rw rt rf)
  have c := rw.sub ((num O 3).mul hs)
  rw [mul_zero,sub_zero] at c
  have d := b.neg.div c nw
  rw [zero_sub,neg_neg,add_sub_cancel_right] at d
  have u := c.nonzero nw
  convert d using 1
  unfold correction
  apply (eq_div_iff u).mpr
  push_cast
  ring

end QSR.Integration.Ord.AxisField.Lower.Bounded1
