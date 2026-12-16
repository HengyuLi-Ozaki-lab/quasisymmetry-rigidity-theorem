import EngineAJ
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.CrossAJ
open CrossAF QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 600000000
set_option maxRecDepth 160000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {η ρ : K} {co : ConstantsIn O}


theorem finish (co : ConstantsIn O) (g : Tangent69 h O η)
    {A R D H F G Z E a b S j w t : ResidueField O}
    (nt : t≠0) (nw : w≠0) (tr : 4*a*b+7*w^2≠0)
    (da : Pair74 h O η 1 a 0) (db : Pair74 h O η 1 b 0)
    (ds : Pair74 h O η 1 S 0) (dj : Pair74 h O η 1 j 0)
    (dw : Pair74 h O η 1 w 0) (dt : Pair74 h O η 1 t (2*t))
    (dz : Pair74 h O η ρ Z (E*w/2-2*Z)) (de : Pair74 h O η ρ E 0)
    (dA : Pair74 h O η ρ A (D - E*S/(2*t) + E*a*b/2 + E*j*w/8 + 3*E*t*w/16 - 3*E*w^2/16 + H + Z*t/4 - Z*w/2))
    (dR : Pair74 h O η ρ R (-4*A - E*S/(2*t) + E*a*b/2 + E*j*t/4 - 5*E*t*w/8 + E*w^2/2 + 4*H + Z*j + Z*t - 13*Z*w/2))
    (dD : Pair74 h O η ρ D (E*S/(2*t) - E*a*b/2 - E*j*w/4 - E*t^2/8 - E*t*w/8 + 7*E*w^2/8 + F - 2*H - Z*t/2 + Z*w))
    (dH : Pair74 h O η ρ H (-E*S/(2*t) + E*a*b/2 + E*t*w/4 + G + 2*H - Z*t/2 + 3*Z*w))
    (r0 : -2*A + D - E*S/(2*t) + E*a*b/2 + 3*E*j*w/8 + 3*E*t*w/16 - 5*E*w^2/16 + H + Z*t/4 - 13*Z*w/2=0)
    (r1 : 2*D - 8*E*S/t - E*a*b - E*t^2/8 + 5*E*w^2/4 + F - G - 2*H + Z*t/2 - 13*Z*w=0)
    (r2 : 90*A - 13*D + 917*E*S/(2*t) - 13*E*a*b/2 - 3*E*j^2 - 3*E*j*t + 25*E*j*w/8 - E*t^2/4 + 197*E*t*w/16 - 2491*E*w^2/16 + 2*F + 26*G - 61*H + 24*R + 12*Z*j - 189*Z*t/4 + 1557*Z*w/2=0)

    (nz : A=0 → R=0 → D=0 → H=0 → F=0 → G=0 → Z=0 → E=0 → False) : False := by
  letI : CharZero (ResidueField O) := co.characteristic
  have k0 : Pair74 h O η ρ ((S/t)*E) (-2*((S/t)*E)) := by
    convert (divW1e ds dt nt).times de using 1 <;> rw [mul_div_cancel_right₀ _ nt] <;> ring
  have k1 : Pair74 h O η ρ ((a*b)*E) (0) := by
    convert (da.times db).times de using 1 <;> ring
  have k2 : Pair74 h O η ρ ((j*w)*E) (0) := by
    convert (dj.times dw).times de using 1 <;> ring
  have k3 : Pair74 h O η ρ ((j*t)*E) (2*((j*t)*E)) := by
    convert (dj.times dt).times de using 1 <;> ring
  have k4 : Pair74 h O η ρ ((j*j)*E) (0) := by
    convert (dj.times dj).times de using 1 <;> ring
  have k5 : Pair74 h O η ρ ((t*t)*E) (4*((t*t)*E)) := by
    convert (dt.times dt).times de using 1 <;> ring
  have k6 : Pair74 h O η ρ ((t*w)*E) (2*((t*w)*E)) := by
    convert (dt.times dw).times de using 1 <;> ring
  have k7 : Pair74 h O η ρ ((w*w)*E) (0) := by
    convert (dw.times dw).times de using 1 <;> ring
  have k8 : Pair74 h O η ρ ((w)*Z) (((w*w)*E)/2 - 2*((w)*Z)) := by
    convert dw.times dz using 1 <;> ring
  have k9 : Pair74 h O η ρ ((t)*Z) (((t*w)*E)/2) := by
    convert dt.times dz using 1 <;> ring
  have k10 : Pair74 h O η ρ ((j)*Z) (-2*((j)*Z) + ((j*w)*E)/2) := by
    convert dj.times dz using 1 <;> ring
  have kA : Pair74 h O η ρ A (D + H - ((S/t)*E)/2 + ((a*b)*E)/2 + ((j*w)*E)/8 + 3*((t*w)*E)/16 - 3*((w*w)*E)/16 - ((w)*Z)/2 + ((t)*Z)/4) := by
    convert dA using 1
    simp only [div_mul_eq_div_div,div_eq_mul_inv,mul_inv_rev]
    ring
  have kR : Pair74 h O η ρ R (-4*A + 4*H - ((S/t)*E)/2 + ((a*b)*E)/2 + ((j)*Z) + ((j*t)*E)/4 - 5*((t*w)*E)/8 + ((w*w)*E)/2 - 13*((w)*Z)/2 + ((t)*Z)) := by
    convert dR using 1
    simp only [div_mul_eq_div_div,div_eq_mul_inv,mul_inv_rev]
    ring
  have kD : Pair74 h O η ρ D (F - 2*H + ((S/t)*E)/2 - ((a*b)*E)/2 - ((j*w)*E)/4 - ((t*t)*E)/8 - ((t*w)*E)/8 + 7*((w*w)*E)/8 + ((w)*Z) - ((t)*Z)/2) := by
    convert dD using 1
    simp only [div_mul_eq_div_div,div_eq_mul_inv,mul_inv_rev]
    ring
  have kH : Pair74 h O η ρ H (G + 2*H - ((S/t)*E)/2 + ((a*b)*E)/2 + ((t*w)*E)/4 + 3*((w)*Z) - ((t)*Z)/2) := by
    convert dH using 1
    simp only [div_mul_eq_div_div,div_eq_mul_inv,mul_inv_rev]
    ring
  have h0 : -2*A + D + H - ((S/t)*E)/2 + ((a*b)*E)/2 + 3*((j*w)*E)/8 + 3*((t*w)*E)/16 - 5*((w*w)*E)/16 - 13*((w)*Z)/2 + ((t)*Z)/4=0 := by
    have e : -2*A + D + H - ((S/t)*E)/2 + ((a*b)*E)/2 + 3*((j*w)*E)/8 + 3*((t*w)*E)/16 - 5*((w*w)*E)/16 - 13*((w)*Z)/2 + ((t)*Z)/4=(-2*A + D - E*S/(2*t) + E*a*b/2 + 3*E*j*w/8 + 3*E*t*w/16 - 5*E*w^2/16 + H + Z*t/4 - 13*Z*w/2) := by simp only [div_mul_eq_div_div,div_eq_mul_inv,mul_inv_rev]; ring
    rw [e,r0]
  have h1 : 2*D + F - G - 2*H - 8*((S/t)*E) - ((a*b)*E) - ((t*t)*E)/8 + 5*((w*w)*E)/4 - 13*((w)*Z) + ((t)*Z)/2=0 := by
    have e : 2*D + F - G - 2*H - 8*((S/t)*E) - ((a*b)*E) - ((t*t)*E)/8 + 5*((w*w)*E)/4 - 13*((w)*Z) + ((t)*Z)/2=(2*D - 8*E*S/t - E*a*b - E*t^2/8 + 5*E*w^2/4 + F - G - 2*H + Z*t/2 - 13*Z*w) := by simp only [div_mul_eq_div_div,div_eq_mul_inv,mul_inv_rev]; ring
    rw [e,r1]
  have h2 : 90*A - 13*D + 2*F + 26*G - 61*H + 24*R + 917*((S/t)*E)/2 - 13*((a*b)*E)/2 + 12*((j)*Z) + 25*((j*w)*E)/8 - 3*((j*t)*E) - 3*((j*j)*E) - ((t*t)*E)/4 + 197*((t*w)*E)/16 - 2491*((w*w)*E)/16 + 1557*((w)*Z)/2 - 189*((t)*Z)/4=0 := by
    have e : 90*A - 13*D + 2*F + 26*G - 61*H + 24*R + 917*((S/t)*E)/2 - 13*((a*b)*E)/2 + 12*((j)*Z) + 25*((j*w)*E)/8 - 3*((j*t)*E) - 3*((j*j)*E) - ((t*t)*E)/4 + 197*((t*w)*E)/16 - 2491*((w*w)*E)/16 + 1557*((w)*Z)/2 - 189*((t)*Z)/4=(90*A - 13*D + 917*E*S/(2*t) - 13*E*a*b/2 - 3*E*j^2 - 3*E*j*t + 25*E*j*w/8 - E*t^2/4 + 197*E*t*w/16 - 2491*E*w^2/16 + 2*F + 26*G - 61*H + 24*R + 12*Z*j - 189*Z*t/4 + 1557*Z*w/2) := by simp only [div_mul_eq_div_div,div_eq_mul_inv,mul_inv_rev]; ring
    rw [e,r2]

  obtain ⟨m0,m1,out⟩ := engine co g kA kR kD kH k0 k1 k2 k3 k4 k5 k6 k7 k8 k9 k10 h0 h1 h2
  have e0 : E=0 := by
    apply (mul_eq_zero.mp (show E*(4*a*b+7*w^2)=0 from ?_)).resolve_right tr
    linear_combination m1
  have z0 : Z=0 := by
    rw [e0] at m0
    apply (mul_eq_zero.mp (show Z*w=0 from ?_)).resolve_right nw
    linear_combination (-1/3)*m0
  obtain ⟨q0,q1,q2,q3,q4,q5⟩ := out (by rw [e0,mul_zero]) (by rw [e0,mul_zero])
    (by rw [e0,mul_zero]) (by rw [e0,mul_zero]) (by rw [e0,mul_zero]) (by rw [e0,mul_zero])
    (by rw [e0,mul_zero]) (by rw [e0,mul_zero]) (by rw [z0,mul_zero]) (by rw [z0,mul_zero])
    (by rw [z0,mul_zero])
  exact nz q0 q1 q2 q3 q4 q5 z0 e0

end QSR.Integration.Ord.AxisField.Lower.CrossAJ
