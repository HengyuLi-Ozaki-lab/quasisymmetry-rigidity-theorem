import PairGw
import PositiveGw
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.HarmonicGw
set_option synthInstance.maxHeartbeats 360000
set_option maxHeartbeats 200000000
set_option maxRecDepth 160000

theorem reduceJ (A B C D F J : ℝ)
    (a : A*J^2+B*J+C=0) (b : D*J+F=0) :
    A*F^2-B*D*F+C*D^2=0 := by
  linear_combination D^2*a + (A*F-A*D*J-B*D)*b

theorem ordinary (E T J L : ℝ) (nt : T<0)
    (e : (4*T-1)*E-(2*T-1)=0)
    (ha : fastA E T J L=0) (hb : fastB E T J L=0) : False := by
  have t4 : 4*T-1≠0 := by linarith
  have t2 : 2*T-1≠0 := by linarith
  have et : E=(2*T-1)/(4*T-1) := by apply (eq_div_iff t4).mpr;linear_combination e
  subst E
  let A := 64*(T - 1)*(2*T - 1)^2*(4*T - 1)
  let B := 8*(2*T - 1)*(16*L*T^2 - 16*L*T + 3*L + 4*T)
  let C := -2*(T - 1)*(4*T - 1)*(4*L^2*T - L^2 + 64*T^3 - 32*T^2)
  let D := 32*T*(8*T^2 - 9*T + 2)
  let F := 16*L^2*T^2 - 8*L^2*T + L^2 + 64*L*T^2 - 16*L*T + 256*T^4 - 192*T^3

  have a : A*J^2+B*J+C=0 := by
    rw [←zero_mul (((4*T-1)^2):ℝ),←ha]
    unfold A B C fastA
    field_simp
    ring
  have b : D*J+F=0 := by
    apply mul_left_cancel₀ t2
    rw [mul_zero,←zero_mul (((4*T-1)^2):ℝ),←hb]
    unfold D F fastB
    field_simp
    ring
  have p := reduceJ A B C D F J a b
  apply no_ordinary (-T) L (neg_pos.mpr nt)
  unfold A B C D F at p
  unfold qa qb qc qd qe
  linear_combination p/64

end QSR.Integration.Ord.AxisField.Lower.HarmonicGw
