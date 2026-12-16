import PrimitiveSta
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.StationaryStrong
open QSR.Target QSR.LocalJet Third IsLocalRing Fast PackT
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 1100000000
set_option maxRecDepth 148000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {co : ConstantsIn O}

open Time0s Time0t EndW0r FaceZ Spectrum0x TraceGa

theorem balanced (co : ConstantsIn O) {e c a w z b t j y : K}
    (ne : e≠0) (ie : e∈O) (ic : c∈O) (ia : a∈O) (iw : w∈O) (ib : b∈O)
    (it : t∈O) (ij : j∈O)
    (bz : e^2*z= -4+e^2*b) (q : 2*(2*w^2+c)-4*c*e*w+3*c^2*e^2=e^3*j)
    (hy : y=z*(4*w^2+2*c)+4*a^2*e^2*t-4*c^2) :
    y^2-32*c^3*z∈O := by
  let M := 4*b*c*w-4*j+e*(-3*b*c^2+4*a^2*t)+e^2*b*j
  have im : M∈O := by
    have i3 := numeral co 3
    have i4 := numeral co 4
    unfold M
    repeat' first | assumption | apply dif | apply sum | apply prod | apply pwr | apply minus
  have y1 : e*y= -16*c*w+8*c^2*e+e^2*M := by
    apply mul_left_cancel₀ ne
    rw [←mul_assoc,←pow_two,hy,mul_sub,mul_add,←mul_assoc,bz]
    unfold M
    linear_combination (-4+e^2*b)*q
  have z1 : y^2-32*c^3*z =
      64*c^2*(-3*c^2+e*j)+64*c^4-32*c*w*M+16*c^2*e*M+e^2*M^2-32*c^3*b := by
    apply mul_left_cancel₀ (pow_ne_zero 2 ne)
    rw [mul_sub,←mul_pow,y1,mul_left_comm (e^2) _ z,bz]
    linear_combination 64*c^2*q
  rw [z1]
  have i3 := numeral co 3
  have i16 := numeral co 16
  have i32 := numeral co 32
  have i64 := numeral co 64
  repeat' first | assumption | apply dif | apply sum | apply prod | apply pwr | apply minus

noncomputable def point (h : Ready u m) : K :=
  (P h-q68 h*U₀ h/2-(q68 h)^2)/(q68 h)^2
noncomputable def sqU (h : Ready u m) : K := 2*U₀ h/q68 h
noncomputable def valY (h : Ready u m) : K := 2*mass h/q68 h
noncomputable def normA (h : Ready u m) : K := 4*(realInclusion m.a)^2/(q68 h)^3
noncomputable def drive (h : Ready u m) : K := 2*realInclusion m.a*
    (realInclusion m.lam-2*torque h)/(q68 h)^2
noncomputable def jet (h : Ready u m) : K := 2*δ (point h)-valY h

theorem nz (h : Ready u m) : q68 h≠0 :=
  mul_ne_zero ((map_ne_zero (algebraMap ℂ K)).mpr (Complex.ofReal_ne_zero.mpr m.a_ne))
    ((map_ne_zero (algebraMap ℂ K)).mpr
      (Complex.ofReal_ne_zero.mpr (right_ne_zero_of_mul m.laws.elliptic.ne')))

theorem ci (h : Ready u m) (co : ConstantsIn O) :
    (q68 h)⁻¹∈O := by
  simpa only [map_inv₀,map_mul] using co (((m.a:ℂ)*(m.b:ℂ))⁻¹)

theorem reciprocal (co : ConstantsIn O) (n : ℕ) [n.AtLeastTwo] :
    (OfNat.ofNat n : K)⁻¹∈O := by
  simpa only [map_inv₀,map_natCast] using co ((n:ℂ)⁻¹)

theorem scaled (h : Ready u m) :
    4*(q68 h)^2*point h=U₀ h*(4*W h^2+2*q68 h)+4*(realInclusion m.a)^2/U₀ h-4*(q68 h)^2 := by
  have i := nz h
  rw [point,P_expand,mul_assoc,mul_div_cancel₀ _ (pow_ne_zero 2 i)]
  ring

end QSR.Integration.Ord.AxisField.Lower.StationaryStrong
