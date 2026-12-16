import UnderAB
import ReadAB
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast PackT
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 180000000
set_option maxRecDepth 200000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {e : K}
namespace SmallAB
open FaceZ



noncomputable def cst (m : Mark Ω B Ψ) : ℂ := m.a*(m.b:ℂ)
noncomputable def aux0 (a b l p t : ℂ) := a*b+b^2*t-a*b*p/2-a*b^2*l/4
noncomputable def aux2 (a b l p t : ℂ) := 1-b*l/4+p-b*t/(2*a)
noncomputable def u0 (m : Mark Ω B Ψ) (r : Remaining) : ℂ :=
  aux0 m.a m.b m.lam (r.p₂ 0) (r.p₂ 2)
noncomputable def u1 (m : Mark Ω B Ψ) (r : Remaining) : ℂ := 3*(m.b:ℂ)*(r.p₂ 1)/2
noncomputable def u2 (m : Mark Ω B Ψ) (r : Remaining) : ℂ :=
  aux2 m.a m.b m.lam (r.p₂ 0) (r.p₂ 2)

theorem rad_val (r : Remaining) (co : ConstantsIn O) {w x d : ResidueField O}
    (rw : Reduces O (W h) w) (rx : Reduces O (X h) x) (rd : Reduces O (δ (X h)) d)
    (lo : Reduces O (label h r) 0) :
    d= -3*w*x+putConstant co (u0 m r)+putConstant co (u1 m r)*w+putConstant co (u2 m r)*w^2 := by
  letI : CharZero (ResidueField O) := co.characteristic
  have a := co.specialize (m.a:ℂ)
  have b := co.specialize (m.b:ℂ)
  have l := co.specialize (m.lam:ℂ)
  have p := co.specialize (r.p₂ 0:ℂ)
  have q := co.specialize (r.p₂ 1:ℂ)
  have t := co.specialize (r.p₂ 2:ℂ)
  have rad := (((((((((((((num O 12).mul a).mul rw).mul rx).sub
    (((num O 4).mul a).mul (rw.pow 2))).sub (((num O 4).mul (a.pow 2)).mul b)).add
    (((num O 4).mul a).mul rd)).sub ((((num O 4).mul a).mul (b.pow 2)).mul t)).add
    ((((num O 2).mul (a.pow 2)).mul b).mul p)).sub
    (((((num O 6).mul a).mul b).mul q).mul rw)).add (((a.pow 2).mul (b.pow 2)).mul l)).add
    (((a.mul b).mul l).mul (rw.pow 2))).sub ((((num O 4).mul a).mul p).mul (rw.pow 2))).add
    ((((num O 2).mul b).mul t).mul (rw.pow 2))
  simp only [Nat.cast_ofNat] at rad
  have eq := rad.unique lo
  have na := (map_ne_zero (putConstant co)).mpr (Complex.ofReal_ne_zero.mpr m.a_ne)
  simp only [u0,u1,u2,aux0,aux2,map_mul,map_div₀,map_ofNat,map_one,map_pow,map_sub,map_add]
  apply mul_left_cancel₀ (mul_ne_zero (show (4:ResidueField O) ≠ 0 by norm_num) na)
  have z := div_mul_cancel₀ (putConstant co (m.b:ℂ)*putConstant co (r.p₂ 2:ℂ)) (mul_ne_zero (show (2:ResidueField O) ≠ 0 by norm_num) na)
  linear_combination eq + 2*w^2*z

theorem boxes (r : Remaining) (rows : FieldRows h r) (g : TangentT1 h O)
    (co : ConstantsIn O) (mw : W h ∈ O)
    (sk : Reduces O (k h)⁻¹ 0) (sm : Reduces O (torque h/k h) 0) :
    Reduces O (label h r) 0 ∧ Reduces O (expr h r) 0 := by
  have nk : k h ≠ 0 := inc_ne (curvature_nonzero h)
  obtain ⟨p,q⟩ := vanish r rows g co mw sk sm
  rw [topRead,inv_pow,inv_mul_cancel_left₀ (pow_ne_zero _ nk)] at q
  exact ⟨p,q⟩

end SmallAB
end QSR.Integration.Ord.AxisField.Lower
