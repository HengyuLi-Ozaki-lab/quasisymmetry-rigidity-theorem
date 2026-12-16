import Slots0at
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.Scale0at
open QSR.Target QSR.LocalJet Third IsLocalRing Fast PackT FaceZ Normal0as
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 240000000
set_option maxRecDepth 230000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K}
variable {κ f y π : ResidueField O}
variable {s : K} {σ : ℕ→K}

variable {j : ℕ} {z : K} {q A P T w t : ResidueField O}

theorem Scene.shear (c : Scene h O s w t) :
    16*δ (W h) = -(16*((W h)^2+realInclusion m.a*realInclusion m.b)) -
       4*realInclusion m.a*(realInclusion m.lam - 2*torque h)*s^2 -
       (realInclusion m.a)^2*(s^2)^2 := by
  have v : δ (W h) + realInclusion m.a * realInclusion m.b + (W h)^2 =
       realInclusion m.a*realInclusion m.lam/(k h)^2 - (realInclusion m.a)^2 / (k h)^4 -
       2*(realInclusion m.a*torque h/(k h)^2) := shear_law h
  rw [c.eq]
  linear_combination 16 * v

theorem velocity (c : Scene h O s w t)
    (p : Probe (intrinsic h) O s (deriv s) j z q)
    (v : Marked (intrinsic h) O (deriv s) j z (δ s) 1 A)
    (hw : Marked (intrinsic h) O (deriv s) j z (W h) w P)
    (ht : Marked (intrinsic h) O (deriv s) j z (torque h) t T) : P=0 := by
  letI : CharZero (ResidueField O) := p.co.characteristic
  have ar := p.val (m.a:ℂ)
  have br := p.val (m.b:ℂ)
  have lr := p.val (m.lam:ℂ)
  have two := p.num 2
  have four := p.num 4
  have N := p.num 16
  simp only [Nat.cast_ofNat] at two four N
  have ds := p.param.pow p 2
  have d := ((N.mul ((hw.pow p 2).add (ar.mul br p)) p).neg.sub
    (((four.mul ar p).mul (lr.sub (two.mul ht p)) p).mul ds p)).sub
    ((ar.pow p 2).mul (ds.pow p 2) p)
  have u := p.param.mul d p
  simp only [zero_mul,zero_add] at u
  have g := N.mul (v.mul (hw.euler p) p) p
  have e : s * (-(16*((W h)^2+realInclusion m.a*realInclusion m.b)) -
       4*realInclusion m.a*(realInclusion m.lam - 2*torque h)*s^2 -
       (realInclusion m.a)^2*(s^2)^2) = 16*(δ s*(s*deriv s (W h))) := by
    rw [← c.shear,mul_left_comm (δ s),show δ s*deriv s (W h)=δ (W h) from
      mul_inv_cancel_left₀ (v.rx.nonzero one_ne_zero) _]
    ring
  rw [← e] at g
  have rate := g.unique u
  simp only [zero_mul,mul_zero,add_zero,zero_add,one_mul] at rate
  exact (mul_eq_zero.mp ((mul_eq_zero.mp rate).resolve_left (by norm_num : (16 : ResidueField O)≠0))).resolve_left
    (nonzeroIW1i p.good)

end QSR.Integration.Ord.AxisField.Lower.Scale0at
