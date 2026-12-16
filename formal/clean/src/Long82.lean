import Poly82
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 20000000
set_option maxRecDepth 16000

/-- Eliminate the long B row at a non-null position. The coefficient removed
at the last step is 12 a² p² (x−iy)². -/
theorem long82 {F : Type} [Field F] [CharZero F]
    {a b w l u v x y i p C f q z r M N E : F}
    (na : a ≠ 0) (ii : i^2 = -1) (np : p ≠ 0) (nn : x^2+y^2≠0)
    (hb : poly82B0 a b w l u v 0 x y (i*p) p C f q z r M N (a*E)=0)
    (J : 2*(i*z+r) = -9*i*p^2*E) (A : 2*(i*f+q) = -p*(8*x+i*y)*E)
    (dz : z= -p^2*E) (dM : M=0) (dN : N=0)
    (eq : 2*C+2*x*f+2*y*q-i*p*(7*x^2+6*i*x*y-2*y^2)*E=0) :
    16*f = i*E*p*(37*x-18*i*y) := by
  have nz : x-i*y ≠ 0 := by
    have s : (x-i*y)*(x+i*y) = x^2+y^2 := by linear_combination -y^2*ii
    exact left_ne_zero_of_mul (s.symm ▸ nn)
  have hr : r = -7*i*p^2*E/2 := by linear_combination J/2 - i*dz
  have hq : q = -p*(8*x+i*y)*E/2-i*f := by linear_combination A/2
  have hc : C = i*p*(7*x^2+6*i*x*y-2*y^2)*E/2-x*f-y*q := by
    linear_combination eq/2
  rw [dM,dN,dz,hr,hc,hq] at hb
  simp only [poly82B0,val82_7,val82_8,val82_9,val82_10,val82_11,val82_12,val82_13,
    val82_14,val82_15,val82_16,val82_17,val82_18,val82_19,val82_20,val82_21,val82_22,
    show (0:F)^2=0 by norm_num,show (0:F)^4=0 by norm_num,mul_zero,zero_mul,neg_zero,
    add_zero,zero_add] at hb
  apply mul_left_injective₀ (show 12*a^2*p^2*(x-i*y)^2 ≠ 0 from
    mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ na))
      (pow_ne_zero _ np)) (pow_ne_zero _ nz))
  -- Exact quotient of the difference by i²+1 after eliminating r, C, q, z, M and N.
  linear_combination hb - a*p^2 * (
    E*p*(a^2*b*(74*i*x*y-392*x^2-48*y^2)
      + a*(-864*i^2*x^2*y-216*i^2*y^3
        + l*w*(1155*i*x^2+165*i*y^2+990*x*y)
        + u*(-189*i*x^2-27*i*y^2-162*x*y)
        + w^2*(182*i*x*y-356*x^2+96*y^2)
        - 1006*i*x^3+1343*i*x*y^2-1788*x^2*y+642*y^3)
      + v*w*(378*i*x^2+54*i*y^2+324*x*y))
    - a*f*(24*a*b*(i*x+y)+132*w^2*(i*x+y)+498*i*x*y+450*x^2+516*y^2)
    ) * ii

end QSR.Integration.Ord.AxisField.Lower
