import RealAE
import Trial0w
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





open Fast0w
variable {F : Type} [Field F] [Algebra ℂ F] [CharZero F]
  {a b l p q r α z : ℂ} {w x d e t f j o : F}

theorem trial (tr : Transcendental ℂ w) (na : a≠0) (nb : b≠0)
    (hp : 4*p=12*α-12+8/z+2*b*l-4) (hq : q=0) (hr : 2*b*r=a*(b*l-4))
    (ht : algebraMap ℂ F z*t^2=1)
    (hx : x=algebraMap ℂ F α*w) (hd : d= -algebraMap ℂ F α*(algebraMap ℂ F (a*b)+w^2)) (he : e=2*algebraMap ℂ F α*w*(algebraMap ℂ F (a*b)+w^2))
    (hf : f=t*x) (hj : j=t*(d+x^2)) (ho : o=t*(e+3*x*d+x^3))
    (cases : Choices z α)
    (val : allShape (algebraMap ℂ F a) (algebraMap ℂ F b) (algebraMap ℂ F l) (algebraMap ℂ F p) (algebraMap ℂ F q) (algebraMap ℂ F r) w x d e t f j o=0) :
    z= -1 ∧ α=2/3 := by
  have nw : w≠0 := by intro e;rw [e] at tr;exact tr isAlgebraic_zero
  have ua := (map_ne_zero (algebraMap ℂ F)).mpr na
  have ub := (map_ne_zero (algebraMap ℂ F)).mpr nb
  have i := congrArg (algebraMap ℂ F) hp
  have u := congrArg (algebraMap ℂ F) hq
  have v := congrArg (algebraMap ℂ F) hr
  simp only [map_sub,map_mul,map_div₀,map_ofNat,map_zero,map_add] at i u v
  rw [map_mul] at hd he
  rcases cases with ⟨ez,eα⟩|⟨ez,eα⟩|k
  · have z0 : algebraMap ℂ F z= -4 := by rw [ez,map_neg,map_ofNat]
    have x0 : algebraMap ℂ F α=1 := by rw [eα,map_one]
    have m := trialNeg _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ua ub i u v ht hx hd he hf hj ho z0 x0
    rw [m] at val
    have bad := (mul_eq_zero.mp val).resolve_left
      (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ ua)) nw)
    have n : algebraMap ℂ F 1*w^2+algebraMap ℂ F 0*w+algebraMap ℂ F (a*b)=0 := by
      rw [map_one,map_zero,map_mul,zero_mul,one_mul,add_zero,add_comm]
      exact bad
    exact (one_ne_zero (quadTransN1r tr n).1).elim
  · have z0 : algebraMap ℂ F z=8/7 := by rw [ez,map_div₀,map_ofNat,map_ofNat]
    have x0 : algebraMap ℂ F α=1/4 := by rw [eα,map_div₀,map_one,map_ofNat]
    have m := trialPos _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ua ub i u v ht hx hd he hf hj ho z0 x0
    rw [m,div_eq_zero_iff] at val
    have bad := (mul_eq_zero.mp (val.resolve_right (by norm_num))).resolve_left
      (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ ua)) nw)
    have n : algebraMap ℂ F 98*w^2+algebraMap ℂ F 0*w+algebraMap ℂ F (71*a*b)=0 := by
      simp only [map_ofNat,map_zero,map_mul]
      linear_combination bad
    exact ((by norm_num : (98:ℂ)≠0) (quadTransN1r tr n).1).elim
  exact k

end ConstAE
end QSR.Integration.Ord.AxisField.Lower
