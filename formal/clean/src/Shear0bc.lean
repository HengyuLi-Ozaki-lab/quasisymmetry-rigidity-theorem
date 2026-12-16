import Move0bc
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.Slow0bc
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

open Scale0at (Known deriv)
variable {co : ConstantsIn O} {w x t A B₀ P T q : ResidueField O}
variable {j : ℕ} {z v : K}

theorem leadW (c : Site h O co w x t)
    (p : Probe (intrinsic h) O (time h) (deriv (time h)) j z q)
    (pw : Marked (intrinsic h) O (deriv (time h)) j z (W h) w A)
    (px : Marked (intrinsic h) O (deriv (time h)) j z (X h) x P)
    (pt : Marked (intrinsic h) O (deriv (time h)) j z (torque h) t T) : A=0 := by
  letI : CharZero (ResidueField O) := co.characteristic
  have a := p.val (m.a:ℂ)
  have b := p.val (m.b:ℂ)
  have l := p.val (m.lam:ℂ)
  have two := p.num 2
  simp only [Nat.cast_ofNat] at two
  have d := move c p px pw
  have s := (((d.add (pw.pow p 2)).add (a.mul b p)).sub
    ((a.mul (l.sub (two.mul pt p)) p).mul p.param p)).add
    ((a.pow p 2).mul (p.param.pow p 2) p)
  have v : δ (W h) + (W h)^2 + algebraMap ℂ K (m.a:ℂ)*algebraMap ℂ K (m.b:ℂ) -
      (algebraMap ℂ K (m.a:ℂ)*(algebraMap ℂ K (m.lam:ℂ)-2*torque h))*time h +
      (algebraMap ℂ K (m.a:ℂ))^2*(time h)^2 = 0 := shear h
  rw [v] at s
  have e := s.unique p.zero
  simp only [mul_zero,zero_mul,zero_add,add_zero,sub_zero,zero_pow (by decide : (2:ℕ)≠0),
    Nat.cast_ofNat,Nat.reduceSub,pow_one] at e
  have nz : q≠2 := by simpa only [Nat.cast_ofNat] using p.gap 2
  have bad : w*(2-q)*A=0 := by linear_combination e
  exact (mul_eq_zero.mp bad).resolve_left (mul_ne_zero c.nw (sub_ne_zero.mpr nz.symm))

end QSR.Integration.Ord.AxisField.Lower.Slow0bc
