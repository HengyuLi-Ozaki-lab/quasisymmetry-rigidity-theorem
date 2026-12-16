import OrbitGt
import DefsGu
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.HarmonicGw
set_option synthInstance.maxHeartbeats 360000
set_option maxHeartbeats 200000000
set_option maxRecDepth 160000
open HarmonicGu

noncomputable def fastA (E T J L : ℝ) :=
  256*E^2*J^2*T^2 - 320*E^2*J^2*T + 64*E^2*J^2 + 128*E^2*J*T^3 - 32*E^2*J*T^2 - 64*E^2*J*T + 32*E*J*L*T - 24*E*J*L - 64*E*J*T^3 + 32*E*J*T^2 + 32*E*J*T - 64*E*T^3 + 64*E*T^2 - 2*L^2*T + 2*L^2

noncomputable def fastB (E T J L : ℝ) :=
  -128*E^2*J*T^3 + 224*E^2*J*T^2 - 64*E^2*J*T + 64*E^2*T^2 + 64*E*J*T^3 - 64*E*J*T^2 + 16*E*L*T + 64*E*T^3 - 64*E*T^2 + 2*L^2*T - L^2

theorem pair (E T J B L Kc : ℝ) (ne : E≠0) (nt : T≠0)
    (cb : (2*E-1)*(6*E+3+B)=1)
    (c0 : ex0 1 B (2+6*E) L (16*E) T J Kc=0)
    (c1 : ex1 1 B (2+6*E) L (16*E) T J Kc=0)
    (c2 : ex2 1 B (2+6*E) L (16*E) T J Kc=0)
    (c3 : ex3 1 B (2+6*E) L (16*E) T J Kc=0) :
    fastA E T J L=0 ∧ fastB E T J L=0 ∧
      (2*E+1)*((4*T-1)*E-(2*T-1))=0 := by
  have bp : B= -4*E*T-5*E-2*T-3 := by
    apply mul_left_cancel₀ (show -1048576*E^5≠0 from mul_ne_zero (by norm_num) (pow_ne_zero 5 ne))
    unfold ex3 at c3
    linear_combination c3
  subst B
  refine ⟨?_,?_,?_⟩
  · apply mul_left_cancel₀ (show -131072*E^4*T≠0 from
      mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 4 ne)) nt)
    unfold fastA
    unfold ex0 at c0
    unfold ex2 at c2
    linear_combination c0 + 2*T*J*c2
  · apply mul_left_cancel₀ (show 65536*E^4≠0 from
      mul_ne_zero (by norm_num) (pow_ne_zero 4 ne))
    unfold fastB
    unfold ex1 at c1
    unfold ex2 at c2
    linear_combination c1 - 2*T*c2
  · linear_combination -cb

end QSR.Integration.Ord.AxisField.Lower.HarmonicGw
