import ReflectW1c
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 350000000
set_option maxRecDepth 96000

theorem jetsW1d {k j U : K} (du : δ U = 0) (a : k^3*δ j = U*δ k) :
    k^4*δ^[2] j=U*(k*δ^[2] k-3*δ k^2) ∧
    k^5*δ^[3] j=U*(k^2*δ^[3] k-9*δ k*(k*δ^[2] k)+12*δ k^3) ∧
    k^6*δ^[4] j=U*(k^3*δ^[4] k-12*δ k*(k^2*δ^[3] k)-9*(k*δ^[2] k)^2+
        72*δ k^2*(k*δ^[2] k)-60*δ k^4) := by
  letI : CharZero K := charZero_of_injective_algebraMap (algebraMap ℂ K).injective
  have b : k^4*δ (δ j)=U*(k*δ (δ k)-3*δ k^2) := by
    have d := congrArg δ a
    simp only [Derivation.leibniz,Derivation.leibniz_pow,smul_eq_mul,nsmul_eq_mul,
      du,Nat.cast_ofNat,show 3-1=2 by decide] at d
    linear_combination k*d-3*δ k*a
  have c : k^5*δ (δ (δ j))=U*(k^2*δ (δ (δ k))-9*δ k*(k*δ (δ k))+12*δ k^3) := by
    have d := congrArg δ b
    simp only [map_sub,Derivation.leibniz,Derivation.leibniz_pow,smul_eq_mul,nsmul_eq_mul,
      du,derivative_numeral δ 3,Nat.cast_ofNat,show 4-1=3 by decide,show 2-1=1 by decide] at d
    linear_combination k*d-4*δ k*b
  refine ⟨b,c,?_⟩
  have d := congrArg δ c
  simp only [map_add,map_sub,Derivation.leibniz,Derivation.leibniz_pow,smul_eq_mul,nsmul_eq_mul,
    du,derivative_numeral δ 9,derivative_numeral δ 12,Nat.cast_ofNat,show 5-1=4 by decide,
    show 3-1=2 by decide,show 2-1=1 by decide] at d
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  linear_combination k*d-5*δ k*c

theorem cancelW1d {x y z t U u V W R : K}
    (hu : u=U*x) (hv : V=U*(y-3*x^2)) (hw : W=U*(z-9*x*y+12*x^3))
    (hr : R=U*(t-12*x*z-9*y^2+72*x^2*y-60*x^4)) :
    2*(x*R-t*u+3*u*y^2+18*u*y*x^2+2*u*z*x-6*u*x^4+15*V*y*x-V*z+6*V*x^3+W*y+7*W*x^2)=0 := by
  rw [hu,hv,hw,hr]
  ring

theorem scaledW1d {O : ValuationSubring K} {ε x y z t U v w r : K}
    {a b c p : ResidueField O} (co : ConstantsIn O)
    (rU : Reduces O U a) (rx : ε*x=1)
    (ry : Reduces O (ε^2*y) b) (rz : Reduces O (ε^3*z) c)
    (rt : Reduces O (ε^4*t) p)
    (hv : v=U*(y-3*x^2)) (hw : w=U*(z-9*x*y+12*x^3))
    (hr : r=U*(t-12*x*z-9*y^2+72*x^2*y-60*x^4)) :
    Reduces O (ε^2*v) (a*(b-3)) ∧ Reduces O (ε^3*w) (a*(c-9*b+12)) ∧
    Reduces O (ε^4*r) (a*(p-12*c-9*b^2+72*b-60)) := by
  have n3 : Reduces O 3 3 := by simpa only [map_ofNat] using co.specialize (3:ℂ)
  have n9 : Reduces O 9 9 := by simpa only [map_ofNat] using co.specialize (9:ℂ)
  have n12 : Reduces O 12 12 := by simpa only [map_ofNat] using co.specialize (12:ℂ)
  have n72 : Reduces O 72 72 := by simpa only [map_ofNat] using co.specialize (72:ℂ)
  have n60 : Reduces O 60 60 := by simpa only [map_ofNat] using co.specialize (60:ℂ)
  have i : Reduces O (ε*x) 1 := by rw [rx]; exact Reduces.one O
  refine ⟨?_,?_,?_⟩
  · rw [hv]
    convert rU.mul (ry.sub (n3.mul (i.pow 2))) using 1 <;> ring
  · rw [hw]
    convert rU.mul ((rz.sub ((n9.mul i).mul ry)).add (n12.mul (i.pow 3))) using 1 <;> ring
  · rw [hr]
    convert rU.mul (((((rt.sub ((n12.mul i).mul rz)).sub
      (n9.mul (ry.pow 2))).add ((n72.mul (i.pow 2)).mul ry)).sub
      (n60.mul (i.pow 4)))) using 1 <;> ring

end QSR.Integration.Ord.AxisField.Lower
