import EngineAM
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.CrossAM
open CrossAF QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 600000000
set_option maxRecDepth 160000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {η ρ : K} {co : ConstantsIn O}


theorem drive (co : ConstantsIn O) (g : Tangent69 h O η)
    {u v A R D H F G E w t lam : ResidueField O}
    (eq : 2*u^2 + 4*u*v + v^2 - 2=0) (nz : 2*u+v≠0) (nv : v≠0) (nw : w≠0)
    (a : Pair74 h O η 1 u ((1+u^2)*v)) (b : Pair74 h O η 1 v (-2*v+u*v^2))
    (dt : Pair74 h O η 1 t (t*(2+u*v)))
    (dw : Pair74 h O η 1 w 0) (dj : Pair74 h O η 1 (2*lam) 0)
    (de : Pair74 h O η ρ E (u*v*E))
    (pA : Pair74 h O η ρ A (A*u*v + D + H*u))
    (pR : Pair74 h O η ρ R (-4*A*u*v - 2*A*v^2 - 4*A + 4*H*u + 2*H*v + 2*R*u*v))
    (pD : Pair74 h O η ρ D (-A*v^2 + 3*D*u*v + F - 2*H*u + 2*H*v))
    (pH : Pair74 h O η ρ H (-2*A*u*v^2 + 2*A*v + G + 5*H*u*v + 2*H))
    (a0 : -2*A*u*v - 2*A + D - E*t*u*v/4 - 5*E*u*v*w + 3*E*v^2*w/4 + E*w + H*u=0)
    (a1 : 9*A*u*v^2 + 2*A*v^3 - 4*A*v + 2*D*u + D*v + 9*E*t*u*v^2/4 + 2*E*t*u + E*t*v^3/2 + 15*E*u*v^2*w + 7*E*v^3*w/4 - 11*E*v*w + F*u - G + H*u*v - 2*H=0)
    (a2 : 213*A*u*v^3 + 156*A*u*v + 57*A*v^4 - 120*A*v^2 + 90*A - 75*D*u*v - 18*D*v^2 - 13*D + 51*E*lam*u*v^4/2 - 30*E*lam*u*v^2 - 48*E*lam*u + 15*E*lam*v^5/2 - 27*E*lam*v^3 + 12*E*lam*v + 81*E*t*u*v^3/2 - 63*E*t*u*v/4 + 45*E*t*v^4/4 - 101*E*t*v^2/4 + 6*E*t + 2863*E*u*v^3*w/4 + 506*E*u*v*w + 187*E*v^4*w - 1815*E*v^2*w/4 + 87*E*w + 21*F*u*v + 6*F*v^2 + 2*F + 26*G*u + 3*G*v - 18*H*u*v^2 - 61*H*u - 3*H*v^3 + 39*H*v + 21*R*u*v^3/2 - 18*R*u*v + 3*R*v^4 - 12*R*v^2 + 24*R=0)
    (bad : A=0 → R=0 → D=0 → H=0 → F=0 → G=0 → E=0 → False) : False := by
  letI : CharZero (ResidueField O) := co.characteristic
  generalize ex : 2*u+v=z at nz
  have ev : v=z-2*u := by linear_combination ex
  subst v
  have hz : u^2-z^2/2+1=0 := by linear_combination (-1/2)*eq
  have d := (a.num 2).add b
  simp only [Nat.cast_ofNat] at d
  have du : Pair74 h O η 1 (u) (-2*u^3 + u^2*z - 2*u + z) := by
    convert a using 1 <;> ring
  have dz : Pair74 h O η 1 (z) (-2*u^2*z + u*z^2) := by
    convert d using 1 <;> ring
  have dA : Pair74 h O η ρ (A) (-2*A*u^2 + A*u*z + D + H*u) := by
    convert pA using 1 <;> ring
  have dR : Pair74 h O η ρ (R) (4*A*u*z - 2*A*z^2 - 4*A + 2*H*z - 4*R*u^2 + 2*R*u*z) := by
    convert pR using 1 <;> ring
  have dD : Pair74 h O η ρ (D) (-4*A*u^2 + 4*A*u*z - A*z^2 - 6*D*u^2 + 3*D*u*z + F - 6*H*u + 2*H*z) := by
    convert pD using 1 <;> ring
  have dH : Pair74 h O η ρ (H) (-8*A*u^3 + 8*A*u^2*z - 2*A*u*z^2 - 4*A*u + 2*A*z + G - 10*H*u^2 + 5*H*u*z + 2*H) := by
    convert pH using 1 <;> ring
  have dU : Pair74 h O η ρ ((t*E)) (-4*(t*E)*u^2 + 2*(t*E)*u*z + 2*(t*E)) := by
    convert dt.times de using 1 <;> ring
  have dV : Pair74 h O η ρ ((w*E)) (-2*(w*E)*u^2 + (w*E)*u*z) := by
    convert dw.times de using 1 <;> ring
  have dJ : Pair74 h O η ρ ((2*lam*E)) (-2*(2*lam*E)*u^2 + (2*lam*E)*u*z) := by
    convert dj.times de using 1 <;> ring
  have r0 : -2*A*u*z + 2*A*z^2 - 6*A + D + H*u - (t*E)*u*z/4 + (t*E)*z^2/4 - (t*E)/2 - 8*(w*E)*u*z + 29*(w*E)*z^2/4 - 12*(w*E)=0 := by
    linear_combination a0 + (-4*A - E*t/2 - 13*E*w)*hz
  have r1 : 7*A*u*z^2 - 12*A*u - 4*A*z^3 + 8*A*z + D*z + F*u - G + H*u*z - H*z^2 + 7*(t*E)*u*z^2/4 - 3*(t*E)*u - (t*E)*z^3 + 3*(t*E)*z + 55*(w*E)*u*z^2/2 - 24*(w*E)*u - 71*(w*E)*z^3/4 + 28*(w*E)*z=0 := by
    linear_combination a1 + (-20*A*u + 12*A*z - 5*E*t*u + 3*E*t*z - 46*E*u*w + 39*E*w*z + 2*H)*hz
  have r2 : 123*A*u*z^3 - 96*A*u*z - 96*A*z^4 + 186*A*z^2 + 90*A - 3*D*u*z + 21*D*z^2 - 91*D - 3*F*u*z - 3*F*z^2 + 20*F + 20*G*u + 3*G*z - 24*H*u*z^2 - 91*H*u + 15*H*z^3 + 3*H*z - 3*(2*lam*E)*u*z^4/4 + 3*(2*lam*E)*z^5/4 - 9*(2*lam*E)*z^3/2 + 3*R*u*z^3/2 - 3*R*z^4/2 + 9*R*z^2 + 27*(t*E)*u*z^3/2 - 163*(t*E)*u*z/4 - 45*(t*E)*z^4/4 + 57*(t*E)*z^2 - 137*(t*E)/2 + 2089*(w*E)*u*z^3/4 - 284*(w*E)*u*z - 1599*(w*E)*z^4/4 + 2693*(w*E)*z^2/4 + 180*(w*E)=0 := by
    linear_combination a2 + (792*A*u^2 - 732*A*u*z + 306*A*z^2 - 78*D - 168*E*lam*u^3 + 216*E*lam*u^2*z - 96*E*lam*u*z^2 + 72*E*lam*u + 12*E*lam*z^3 - 12*E*lam*z + 144*E*t*u^2 - 126*E*t*u*z + 45*E*t*z^2 - 149*E*t/2 + 2734*E*u^2*w - 2605*E*u*w*z + 2347*E*w*z^2/2 + 93*E*w + 18*F + 48*H*u - 36*H*z + 36*R*u^2 - 30*R*u*z + 9*R*z^2 - 24*R)*hz
  obtain ⟨z0,rest⟩ := engine co g hz nz nv du dz dA dR dD dH dU dV dJ r0 r1 r2
  have he := (mul_eq_zero.mp z0).resolve_left nw
  obtain ⟨za,zr,zd,zh,zf,zg⟩ := rest (by rw [he,mul_zero]) (by rw [he,mul_zero])
  exact bad za zr zd zh zf zg he

end QSR.Integration.Ord.AxisField.Lower.CrossAM
