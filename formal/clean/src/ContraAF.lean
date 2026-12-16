import DetAF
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
namespace LastAF
open FaceZ





open SmallAB
variable {F : Type} [Field F] [Algebra ℂ F] [CharZero F] {w : F}

open Polynomial in
theorem nonzeroMinor (tr : Transcendental ℂ w) (cc : ℂ) :
    minor (algebraMap ℂ F cc) w ≠ 0 := by
  intro bad
  let p : Polynomial ℂ :=
    C (-841*cc^3)*Polynomial.X + C (-1242*cc^2)*Polynomial.X^3 +
      C (987*cc)*Polynomial.X^5 + C (-328)*Polynomial.X^7
  have eq : p=0 := by
    apply SmallAB.inj tr
    simp only [p,map_zero,map_add,map_mul,map_pow,map_neg,aeval_C,aeval_X,map_ofNat]
    unfold minor at bad
    linear_combination bad
  have j := congrArg (fun q : Polynomial ℂ => q.coeff 7) eq
  simp only [p,coeff_add,coeff_C_mul,coeff_X_pow,coeff_X,coeff_C,coeff_zero] at j
  norm_num at j

open Polynomial in
theorem nonzeroFull (tr : Transcendental ℂ w) (cc u0 u1 u2 v0 v1 v2 p0 p1 p2 : ℂ) (nc : cc≠0)
    (source : 4*(4*v0-u0)+3*cc*(4*v2-u2)≠0) :
    obstruction (algebraMap ℂ F cc) w (algebraMap ℂ F u0) (algebraMap ℂ F u1) (algebraMap ℂ F u2) (algebraMap ℂ F v0) (algebraMap ℂ F v1) (algebraMap ℂ F v2) (algebraMap ℂ F p0) (algebraMap ℂ F p1) (algebraMap ℂ F p2) ≠ 0 := by
  intro bad
  let p : Polynomial ℂ :=
    C (-378450*cc^5*(15*cc*p2 + 17*p0 - 225*u0 + 630*v0)) +
    C (300*cc^4*(-33375*cc*p2 - 529830*cc*u2 + 1551645*cc*v2 + 70664*p0 + 588930*u0 + 1007715*v0))*Polynomial.X^2 +
    C (-975*cc^4*(28337*p1 + 66357*u1 - 1167228*v1))*Polynomial.X^3 +
    C (150*cc^3*(-307683*cc*p2 - 3751041*cc*u2 + 18421734*cc*v2 + 264703*p0 + 1161989*u0 + 3256354*v0))*Polynomial.X^4 +
    C (-375*cc^3*(146437*p1 + 405817*u1 - 4962508*v1))*Polynomial.X^5 +
    C (-300*cc^2*(248943*cc*p2 + 2279402*cc*u2 - 12882293*cc*v2 + 73806*p0 - 63396*u0 + 177039*v0))*Polynomial.X^6 +
    C (-225*cc^2*(122417*p1 + 478437*u1 - 1782348*v1))*Polynomial.X^7 +
    C (-150*cc*(113460*cc*p2 + 1325763*cc*u2 - 4973922*cc*v2 + 267368*p0 + 613404*u0 - 3072456*v0))*Polynomial.X^8 +
    C (-75*cc*(62639*p1 + 219579*u1 - 1340916*v1))*Polynomial.X^9 +
    C (3000*(2466*cc*p2 + 29373*cc*u2 - 116367*cc*v2 + 1640*p0 - 4100*u0 - 47560*v0))*Polynomial.X^10 +
    C (24600*(259*p1 + 799*u1 - 7396*v1))*Polynomial.X^11 +
    C (393600*(6*p2 + 58*u2 - 337*v2))*Polynomial.X^12
  have eq : p=0 := by
    apply SmallAB.inj tr
    simp only [p,map_zero,map_add,map_mul,map_sub,map_pow,map_neg,aeval_C,aeval_X,map_ofNat]
    exact bad
  have all (n : ℕ) := by
    have q := congrArg (fun u : Polynomial ℂ => u.coeff n) eq
    simp only [p,coeff_add,coeff_C_mul,coeff_X_pow,coeff_X,coeff_C,coeff_zero] at q
    exact q
  have h12 : 393600*(6*p2 + 58*u2 - 337*v2)=0 := by simpa using all 12
  have h10 : 3000*(2466*cc*p2 + 29373*cc*u2 - 116367*cc*v2 + 1640*p0 - 4100*u0 - 47560*v0)=0 := by simpa using all 10
  have h8 : -150*cc*(113460*cc*p2 + 1325763*cc*u2 - 4973922*cc*v2 + 267368*p0 + 613404*u0 - 3072456*v0)=0 := by simpa using all 8
  have h6 : -300*cc^2*(248943*cc*p2 + 2279402*cc*u2 - 12882293*cc*v2 + 73806*p0 - 63396*u0 + 177039*v0)=0 := by simpa using all 6
  apply mul_ne_zero (mul_ne_zero (show (16161345137688192000:ℂ)≠0 by norm_num) (pow_ne_zero 2 nc)) source
  linear_combination (-24620077871155)*cc^3*h12 + (137806037424)*cc^2*h10 + (502397376960)*cc^1*h8 + (-879365795840)*cc^0*h6

end LastAF
end QSR.Integration.Ord.AxisField.Lower
