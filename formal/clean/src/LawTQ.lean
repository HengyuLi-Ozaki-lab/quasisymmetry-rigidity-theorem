import WitnessTQ
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast PackT
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 720000000
set_option maxRecDepth 200000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {e : K}
namespace CommonTQ
open FaceZ





open Time0s Time0t EndW0r CommonTB CommonTL Normal0as
open Scale0at (deriv)
variable {χ t : ℂ} {r : Remaining}
variable {s z : K} {j : ℕ} {d A B₀ C V₀ : ResidueField O}

open CommonTF (frame_x)

theorem pulse {h : Ready u m} (E : K) (part : E*W h=1) (inv : E=(W h)⁻¹) :
    let U := E^2*k h^2
    let T := E*torque h
    let a := realInclusion m.a
    let b := realInclusion m.b
    let l := realInclusion m.lam
    (δ E-1-a*b*E^2)*U^2+(a*(l*E-2*T)*E^3)*U-a^2*E^6=0 := by
  let a := realInclusion m.a
  let l := realInclusion m.lam
  have nk : k h≠0 := inc_ne (curvature_nonzero h)
  have law : δ (W h)+q68 h+W h^2=a*l/k h^2-a^2/k h^4-2*(a*torque h/k h^2) := shear_law h
  have sp : δ E= -(E^2 * δ (W h)) := by
    rw [inv,Derivation.leibniz_inv,smul_eq_mul]
    ring
  have law0 : (δ (W h)+q68 h+W h^2)*k h^4=
      a*l*k h^2-a^2-2*a*torque h*k h^2 := by
    rw [law]
    field_simp
    ring
  change (δ E-1-q68 h*E^2)*(E^2*k h^2)^2+(a*(l*E-2*(E*torque h))*E^3)*(E^2*k h^2)-a^2*E^6=0
  rw [sp]
  linear_combination -E^6*law0+E^4*k h^4*(E*W h+1)*part

theorem freeze (p : Issue h O (eps h) j z d)
    (e : AtomAt p (δ (eps h)) 1 V₀)
    (v : AtomAt p (eps h^2*k h^2) (putConstant p.co χ) B₀)
    (u : AtomAt p (eps h*torque h) (putConstant p.co t) C)
    (part : eps h*W h=1) (nc : putConstant p.co χ≠0) : V₀=0 := by
  have a := p.val (m.a:ℂ)
  have b := p.val (m.b:ℂ)
  have l := p.val (m.lam:ℂ)
  have two : AtomAt p 2 2 0 := by simpa only [Nat.cast_ofNat] using p.num 2
  have e2 := p.param.pow p 2
  have e3 := p.param.pow p 3
  have e6 := p.param.pow p 6
  have g := ((e.sub p.one).sub ((a.mul b p).mul e2 p)).mul (v.pow p 2) p
  have y := ((a.mul ((l.mul p.param p).sub (two.mul u p)) p).mul e3 p).mul v p
  have k := (g.add y).sub ((a.pow p 2).mul e6 p)
  have h0 := pulse _ part rfl
  dsimp only at h0
  erw [h0] at k
  have q := k.unique p.zero
  simp only [zero_pow (by decide : 2≠0),zero_pow (by decide : 3≠0),zero_pow (by decide : 6≠0),
    mul_zero,zero_mul,sub_zero,sub_self,add_zero,zero_add] at q
  exact (mul_eq_zero.mp q).resolve_right (pow_ne_zero _ nc)

end CommonTQ
end QSR.Integration.Ord.AxisField.Lower
