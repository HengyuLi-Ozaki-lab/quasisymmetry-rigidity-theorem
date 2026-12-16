import Assembly64
noncomputable section
namespace QSR.Integration.Ord.AxisField.Fast
open QSR.Target QSR.LocalJet Third IsLocalRing Lower Lower.Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 8000000
set_option maxRecDepth 9000

/-- P0,P1,P2,P3,H0,H1,H2,G0,B0,B1 in the ten normalized coordinates. -/
def Linear66 {F : Type} [Field F] (a b l : F) (y : Fin 10 → F) : Prop :=
  (2)*(y 0) + (8)*(y 1) + (-56)*(y 9) = 0 ∧
  (24)*(y 1) + (6)*(y 2) + (8)*(y 3) + (-208)*(y 9) = 0 ∧
  (32)*(y 3) + (8)*(y 4) + (8)*(y 5) + (-288)*(y 9) = 0 ∧
  (40)*(y 5) + (10)*(y 6) + (8)*(y 7) = 0 ∧
  (8)*(y 1) + (2)*(y 2) + (2)*(y 4) + (-120)*(y 9) = 0 ∧
  (16)*(y 3) + (4)*(y 4) + (2)*(y 6) + (-144)*(y 9) = 0 ∧
  (24)*(y 5) + (6)*(y 6) + (2)*(y 8) = 0 ∧
  (8)*(y 3) + (2)*(y 4) + (-72)*(y 9) = 0 ∧
  (384*a + 288*b)*(y 0) + (3072*a + 5760*b + 2016*l)*(y 1) + (1152*a + 1152*b + 504*l)*(y 2) + (2720*a + 2304*b + 1056*l)*(y 3) + (808*a + 192*b + 96*l)*(y 4) + (352*a + 192*b + 96*l)*(y 5) + (-61472*a - 54912*b - 20928*l)*(y 9) = 0 ∧
  (1296*a)*(y 0) + (8544*a + 9216*b + 2304*l)*(y 1) + (840*a + 2304*b + 576*l)*(y 2) + (9408*a + 11520*b + 4608*l)*(y 3) + (5272*a + 2112*b + 960*l)*(y 4) + (4128*a + 3072*b + 1440*l)*(y 5) + (1064*a + 240*b + 120*l)*(y 6) + (352*a + 192*b + 96*l)*(y 7) + (-228448*a - 155904*b - 54528*l)*(y 9) = 0

theorem linear66_zero {F : Type} [Field F] [CharZero F] {a b l : F} {y : Fin 10 → F}
    (nz : a ≠ 0) (mat : Linear66 a b l y) : ∀ i, y i = 0 := by
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := mat
  have e9 : y 9 = 0 := by
    apply mul_left_cancel₀ (mul_ne_zero (show (1152:F) ≠ 0 by norm_num) nz)
    rw [mul_zero]
    linear_combination (-648*a)*h0 + (260*a - 384*b - 96*l)*h1 + (-296*a - 264*b - 120*l)*h2 + (-44*a - 24*b - 12*l)*h3 + (-1200*a)*h4 + (-312*a)*h5 + (372*a)*h7 + (1)*h9
  have e1 : y 1 = 0 := by
    apply mul_left_cancel₀ (mul_ne_zero (show (3072:F) ≠ 0 by norm_num) nz)
    rw [mul_zero]
    linear_combination (192*a + 144*b)*h0 + (128*a + 192*b + 84*l)*h1 + (44*a + 24*b + 12*l)*h2 + (192*a)*h4 + (36*a)*h7 + (-1)*h8 + (14208*a)*e9
  have e3 : y 3 = 0 := by
    apply mul_left_cancel₀ (show (32:F) ≠ 0 by norm_num)
    rw [mul_zero]
    linear_combination h1 - 3*h4 + 3*h7 + 64*e9
  have e4 : y 4 = 0 := by
    apply mul_left_cancel₀ (show (8:F) ≠ 0 by norm_num)
    rw [mul_zero]
    linear_combination -h1 + 3*h4 + h7 + 224*e9
  have e0 : y 0 = 0 := by
    apply mul_left_cancel₀ (show (2:F) ≠ 0 by norm_num)
    rw [mul_zero]
    linear_combination h0 - 8*e1 + 56*e9
  have e2 : y 2 = 0 := by
    apply mul_left_cancel₀ (show (2:F) ≠ 0 by norm_num)
    rw [mul_zero]
    linear_combination h4 - 8*e1 - 2*e4 + 120*e9
  have e5 : y 5 = 0 := by
    apply mul_left_cancel₀ (show (8:F) ≠ 0 by norm_num)
    rw [mul_zero]
    linear_combination h2 - 4*h7
  have e6 : y 6 = 0 := by
    apply mul_left_cancel₀ (show (2:F) ≠ 0 by norm_num)
    rw [mul_zero]
    linear_combination h5 - 2*h7
  have e7 : y 7 = 0 := by
    apply mul_left_cancel₀ (show (8:F) ≠ 0 by norm_num)
    rw [mul_zero]
    linear_combination h3 - 40*e5 - 10*e6
  have e8 : y 8 = 0 := by
    apply mul_left_cancel₀ (show (2:F) ≠ 0 by norm_num)
    rw [mul_zero]
    linear_combination h6 - 24*e5 - 6*e6
  intro i
  fin_cases i <;> assumption

end QSR.Integration.Ord.AxisField.Fast
