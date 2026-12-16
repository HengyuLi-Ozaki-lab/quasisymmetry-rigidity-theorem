import FinalAC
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
namespace ConstAE
open FaceZ





open Polynomial SmallAB
variable {F : Type} [Field F] [Algebra ℂ F] [CharZero F] {w y : F}

theorem polynomial (tr : Transcendental ℂ w) (s a b c d : ℂ)
    (quad : y^2 = (algebraMap ℂ F) a + (algebraMap ℂ F) b*w + (algebraMap ℂ F) c*w^2 + (algebraMap ℂ F) d*w^3)
    (proj : y*(20*algebraMap ℂ F s-35*w^2-y^2)=16*w*y^2-
      2*(algebraMap ℂ F s+w^2)*(algebraMap ℂ F b+2*algebraMap ℂ F c*w+3*algebraMap ℂ F d*w^2)) :
    ∃ i j : ℂ, y=algebraMap ℂ F i+algebraMap ℂ F j*w := by
  let G : Polynomial ℂ := C a + C b*Polynomial.X + C c*Polynomial.X^2 + C d*Polynomial.X^3
  let P : Polynomial ℂ := C 20*C s-C 35*Polynomial.X^2-G
  let Q : Polynomial ℂ := C 16*Polynomial.X*G -
    C 2*(C s+Polynomial.X^2)*(C b+C (2*c)*Polynomial.X+C (3*d)*Polynomial.X^2)
  have q : y*aeval w P = aeval w Q := by
    rw [quad] at proj
    simpa only [P,Q,G,map_add,map_mul,map_pow,map_sub,aeval_C,aeval_X,map_ofNat] using proj
  have g : y^2=aeval w G := by simpa only [G,map_add,map_mul,map_pow,aeval_C,aeval_X] using quad
  by_cases hp : aeval w P = 0
  · have q0 : Q=0 := by apply inj tr;rw [←q,hp,mul_zero,map_zero]
    have p0 : P=0 := by apply inj tr;rw [hp,map_zero]
    have e : (C (10*d)*Polynomial.X^4+C (12*c)*Polynomial.X^3+C (14*b-6*s*d)*Polynomial.X^2+
        C (16*a-4*s*c)*Polynomial.X+C (-2*s*b) : Polynomial ℂ)=0 := by
      rw [←q0]
      simp only [Q,G,map_mul,map_sub,map_neg,map_ofNat]
      ring
    have eq : (C (20*s-a)-C b*Polynomial.X-C (35+c)*Polynomial.X^2-C d*Polynomial.X^3 :
        Polynomial ℂ)=0 := by
      rw [←p0]
      simp only [P,G,map_mul,map_sub,map_neg,map_add,map_ofNat]
      ring
    have v := congrArg (fun t : Polynomial ℂ => t.coeff 3) e
    have t := congrArg (fun t : Polynomial ℂ => t.coeff 2) eq
    simp only [coeff_add,coeff_sub,coeff_C_mul,coeff_X_pow,coeff_X,coeff_C,coeff_zero] at v t
    have h1 : 12*c=0 := by simpa using v
    have h2 : -c + -35=0 := by simpa using t
    exfalso
    have h0 : (35:ℂ)=0 := by linear_combination -h2-h1/12
    norm_num at h0
  apply rational tr P Q G hp q g
  unfold G
  compute_degree!

end ConstAE
end QSR.Integration.Ord.AxisField.Lower
