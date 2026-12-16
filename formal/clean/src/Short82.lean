import Linear82
import Poly82
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
set_option maxHeartbeats 6500000
set_option maxRecDepth 12000

theorem short82 {F : Type} [Field F] [CharZero F]
    {a b w l u v x y i p C f q z r M N E : F}
    (na : a ≠ 0) (ii : i^2 = -1) (np : p ≠ 0) (nn : x^2+y^2≠0)
    (hP0 : poly82P0 a b w l u v 0 x y (i*p) p C f q z r M N (a*E)=0)
    (hP1 : poly82P1 a b w l u v 0 x y (i*p) p C f q z r M N (a*E)=0)
    (hP2 : poly82P2 a b w l u v 0 x y (i*p) p C f q z r M N (a*E)=0)
    (hH0 : poly82H0 a b w l u v 0 x y (i*p) p C f q z r M N (a*E)=0)
    (hG0 : poly82G0 a b w l u v 0 x y (i*p) p C f q z r M N (a*E)=0)
    (hG1 : poly82G1 a b w l u v 0 x y (i*p) p C f q z r M N (a*E)=0) :
    2*(i*z+r) = -9*i*p^2*E ∧ 2*(i*f+q) = -p*(8*x+i*y)*E ∧ z= -p^2*E ∧ M=0 ∧ N=0 ∧
    2*C+2*x*f+2*y*q-i*p*(7*x^2+6*i*x*y-2*y^2)*E=0 := by
  have n3 : 3*a ≠ 0 := mul_ne_zero (by norm_num) na
  have P₁ : 6*i*p*f+6*p*q+2*x*z+2*y*r+2*p^2*(13*x+5*i*y)*E=0 := by
    unfold poly82P1 val82_1 at hP1
    apply mul_left_injective₀ n3
    linear_combination hP1 + 48*a*x*p^2*E*ii
  have P₂ : 8*i*p*z+8*p*r+2*x*M+2*y*N+36*i*p^3*E=0 := by
    unfold poly82P2 val82_2 at hP2
    apply mul_left_injective₀ n3
    linear_combination hP2 + 48*a*i*p^3*E*ii
  have H₀ : 2*p*f-2*i*p*q+2*y*z-2*x*r-3*i*p^2*(5*x+i*y)*E=0 := by
    unfold poly82H0 val82_3 val82_4 at hH0
    apply mul_left_injective₀ n3
    linear_combination hH0 - (12*y+10*a*b+10*w^2)*a*p^2*E*ii
  have G₀ : 2*i*p*z+2*p*r+9*i*p^3*E=0 := by
    unfold poly82G0 val82_5 at hG0
    apply mul_left_injective₀ n3
    linear_combination hG0 + 24*a*i*p^3*E*ii
  have G₁ : 2*i*p*M+2*p*N=0 := by
    unfold poly82G1 val82_6 at hG1
    apply mul_left_injective₀ n3
    linear_combination hG1
  obtain ⟨J,A,Z,m,n⟩ := line82 ii np nn P₁ P₂ H₀ G₀ G₁
  refine ⟨J,A,Z,m,n,?_⟩
  unfold poly82P0 val82_0 at hP0
  apply mul_left_injective₀ n3
  linear_combination hP0 - 18*a*p*x*y*E*ii

end QSR.Integration.Ord.AxisField.Lower
