import Observe0y
import Bound0y

noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.Bound0y
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Time0s Time0t EndW0r FaceZ Spectrum0x
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 30000000
set_option maxRecDepth 90000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K}
variable {co : ConstantsIn O}
variable {w x t : ResidueField O}
variable {r : Remaining}

variable {j f : ResidueField O}

theorem critical (g : Time0u.Base h O co w)
    (rx : Reduces O (X h) x) (ra : Reduces O (A h r) j) (rf : Reduces O (F h) f)
    (q : 2*x=putConstant co (diff m r:ℂ)*w) :
    Reduces O (speedY h) (2*x) ∧ Reduces O (U₀ h*δ (speedY h)) (-(2*x)*j) := by
  have rz := ra.add (rf.div g.shear g.nw)
  rw [←adjust_eq (g.shear.nonzero g.nw)] at rz
  have dg := g.still _ (adjust_mem h r) (as_member rz)
  have r2 : Reduces O 2 2 := by simpa only [Nat.cast_ofNat] using num O 2
  have rc : Reduces O (realInclusion (diff m r)) (putConstant co (diff m r:ℂ)) := co.specialize (diff m r:ℂ)
  have dz := ((rc.mul rf).add dg).sub ((r2.mul rx).mul rz)
  rw [←adjust_rate,add_zero] at dz
  have out : Reduces O (U₀ h)⁻¹ 0 := by
    obtain ⟨s,one,_,small⟩ := pole_inverse g.out
    have sk : Reduces O (k h)⁻¹ 0 := ⟨s,eq_inv_of_mul_eq_one_left one,small⟩
    have u := sk.pow 2
    rw [inv_pow,zero_pow (by decide : 2≠0)] at u
    exact u
  have su := smulW1f out (as_member rz)
  have nu : U₀ h≠0 := pow_ne_zero 2 (inc_ne (curvature_nonzero h))
  rw [adjust,inv_mul_cancel_left₀ nu] at su
  have st := su.add (rc.mul g.shear)
  rw [sub_add_cancel,zero_add,←q] at st
  have id : putConstant co (diff m r:ℂ)*f - 2*x*(j+f/w) = -(2*x)*j := by
    rw [q]
    have nw := g.nw
    field_simp
    ring
  rw [id] at dz
  exact ⟨st,dz⟩

theorem measure (g : Time0u.Base h O co w)
    (rx : Reduces O (X h) x) (ra : Reduces O (A h r) j) (rf : Reduces O (F h) f)
    (q : 2*x=putConstant co (diff m r:ℂ)*w) (nx : x≠0) :
    Reduces O (correct h) (-w*j/(2*x)^2) ∧ Reduces O (remove h) (-w*j/(2*x)^2) := by
  letI : CharZero (ResidueField O) := co.characteristic
  have n : 2*x ≠ 0 := mul_ne_zero two_ne_zero nx
  obtain ⟨rt,rd⟩ := critical g rx ra rf q
  have first := (g.shear.mul rd).div (rt.pow 3) (pow_ne_zero 3 n)
  have id : w*(-(2*x)*j)/(2*x)^3 = -w*j/(2*x)^2 := by
    field_simp
    ring
  rw [←trace_eq h (rt.nonzero n),id] at first
  have dc := g.still _ (correct_mem h) (as_member first)
  have r2 : Reduces O 2 2 := by simpa only [Nat.cast_ofNat] using num O 2
  have v := first.sub ((r2.mul dc).div rt n)
  rw [mul_zero,zero_div,sub_zero,show 2*δ (correct h)/speedY h =
       2*mass h*δ (correct h)/δ (mass h) by rw [speedY,div_div_eq_mul_div];ring] at v
  exact ⟨first,v⟩

end QSR.Integration.Ord.AxisField.Lower.Bound0y
