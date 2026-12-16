import Assembly63
noncomputable section
namespace QSR.Integration.Ord.AxisField.Fast
open QSR.Target QSR.LocalJet Third IsLocalRing Lower Lower.Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 16000000
set_option maxRecDepth 9000

variable {F : Type} [Field F]

def Linear64 (a b l : F) (y : Fin 13 → F) : Prop :=
  (-40)*(y 0) + (4)*(y 1) + (8)*(y 2) + (10*a)*(y 12) = 0 ∧
  (48)*(y 0) + (4)*(y 1) + (-48)*(y 2) + (6)*(y 3) + (8)*(y 4) + (-14*a - 4*b)*(y 12) = 0 ∧
  (1168)*(y 0) + (-8)*(y 1) + (48)*(y 2) + (12)*(y 3) + (-56)*(y 4) + (8)*(y 5) + (8)*(y 6) + (8*a + 8*b)*(y 12) = 0 ∧
  (-16712)*(y 0) + (56)*(y 1) + (2528)*(y 2) + (-8)*(y 3) + (40)*(y 4) + (24)*(y 5) + (-64)*(y 6) + (10)*(y 7) + (8)*(y 8) + (92*a - 8*b)*(y 12) = 0 ∧
  (134664)*(y 0) + (-128)*(y 1) + (-39496)*(y 2) + (184)*(y 3) + (4632)*(y 4) + (24)*(y 6) + (40)*(y 7) + (-72)*(y 8) + (12)*(y 9) + (8)*(y 10) + (-800*a - 80*b)*(y 12) = 0 ∧
  (144)*(y 0) + (44)*(y 1) + (-16)*(y 2) + (16)*(y 3) + (2)*(y 5) + (76*a + 16*b)*(y 12) = 0 ∧
  (-576)*(y 0) + (192)*(y 2) + (72)*(y 3) + (-32)*(y 4) + (20)*(y 5) + (2)*(y 7) + (-300*a - 8*b)*(y 12) = 0 ∧
  (1760)*(y 0) + (24)*(y 1) + (-864)*(y 2) + (-40)*(y 3) + (304)*(y 4) + (104)*(y 5) + (-48)*(y 6) + (24)*(y 7) + (2)*(y 9) + (1040*a + 240*b)*(y 12) = 0 ∧
  (-14656)*(y 0) + (1312)*(y 1) + (2688)*(y 2) + (152)*(y 3) + (-1440)*(y 4) + (-96)*(y 5) + (480)*(y 6) + (140)*(y 7) + (-64)*(y 8) + (28)*(y 9) + (2)*(y 11) + (-2040*a - 976*b)*(y 12) = 0 ∧
  (2760*a + 288*b + 144*l)*(y 0) + (-4*a + 24*b + 12*l)*(y 1) + (-840*a - 288*b - 144*l)*(y 2) + (102*a + 36*b + 18*l)*(y 3) + (112*a + 48*b + 24*l)*(y 4) + (6*a)*(y 5) + (128*a^2 + 64*a*b - 90*a*l - 24*b^2 - 12*b*l)*(y 12) = 0 ∧
  (-3088*a + 8064*b + 3504*l)*(y 0) + (400*a - 48*b - 24*l)*(y 1) + (5520*a - 384*b + 144*l)*(y 2) + (-42*a + 144*b + 36*l)*(y 3) + (-1224*a - 240*b - 168*l)*(y 4) + (142*a + 48*b + 24*l)*(y 5) + (112*a + 48*b + 24*l)*(y 6) + (6*a)*(y 7) + (1038*a^2 - 700*a*b + 96*a*l + 24*b*l)*(y 12) = 0 ∧
  (-219360*a - 73776*b - 50424*l)*(y 0) + (-1776*a + 192*b + 144*l)*(y 1) + (-3152*a + 17088*b + 7872*l)*(y 2) + (464*a + 168*b - 60*l)*(y 3) + (9032*a - 1200*b + 72*l)*(y 4) + (-184*a + 336*b + 72*l)*(y 5) + (-1608*a - 192*b - 192*l)*(y 6) + (182*a + 60*b + 30*l)*(y 7) + (112*a + 48*b + 24*l)*(y 8) + (6*a)*(y 9) + (-12728*a^2 + 1368*a*b + 600*a*l + 192*b^2)*(y 12) = 0 ∧
  (3989640*a + 211920*b + 384696*l)*(y 0) + (5832*a + 1536*b - 96*l)*(y 1) + (-665744*a - 150768*b - 121080*l)*(y 2) + (2984*a + 1392*b + 552*l)*(y 3) + (9944*a + 30000*b + 15192*l)*(y 4) + (252*a + 864*b - 144*l)*(y 5) + (13296*a - 2160*b - 72*l)*(y 6) + (-430*a + 600*b + 120*l)*(y 7) + (-1992*a - 144*b - 216*l)*(y 8) + (222*a + 72*b + 36*l)*(y 9) + (112*a + 48*b + 24*l)*(y 10) + (6*a)*(y 11) + (84324*a^2 + 7240*a*b - 6936*a*l - 1152*b^2 - 528*b*l)*(y 12) = 0

theorem linear64_zero [CharZero F] {a b l : F} {y : Fin 13 → F}
    (nz : a ≠ 0) (mat : Linear64 a b l y) : ∀ j, y j = 0 := by
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12⟩ := mat
  have g0 : (1056)*(y 0) + (-132)*(y 1) + (-30)*(y 3) + (246*a + 156*b - 48*l)*(y 12) = 0 := by
    apply mul_left_cancel₀ nz
    rw [mul_zero]
    linear_combination (15*a) * h0 + (-14*a - 6*b - 3*l) * h1 + (-3*a) * h5 + (1) * h9
  have g1 : (-3648)*(y 0) + (360)*(y 1) + (72)*(y 3) + (-96*a - 480*b + 72*l)*(y 12) = 0 := by
    apply mul_left_cancel₀ nz
    rw [mul_zero]
    linear_combination (-246*a + 12*b) * h0 + (43*a - 12*b) * h1 + (-14*a - 6*b - 3*l) * h2 + (15*a) * h5 + (-3*a) * h6 + (1) * h10
  have g2 : (8640)*(y 0) + (-168)*(y 1) + (12)*(y 3) + (-3564*a + 1320*b + 240*l)*(y 12) = 0 := by
    apply mul_left_cancel₀ nz
    rw [mul_zero]
    linear_combination (1344*a - 24*b) * h0 + (-388*a + 12*b + 6*l) * h1 + (71*a - 24*b) * h2 + (-14*a - 6*b - 3*l) * h3 + (-18*a) * h5 + (15*a) * h6 + (-3*a) * h7 + (1) * h11
  have g3 : (26112)*(y 0) + (-8352)*(y 1) + (-2040)*(y 3) + (31944*a + 1680*b - 3888*l)*(y 12) = 0 := by
    apply mul_left_cancel₀ nz
    rw [mul_zero]
    linear_combination (-3708*a + 24*b) * h0 + (1472*a - 96*b - 36*l) * h1 + (-558*a + 18*l) * h2 + (99*a - 36*b) * h3 + (-14*a - 6*b - 3*l) * h4 + (-306*a) * h5 + (30*a) * h6 + (15*a) * h7 + (-3*a) * h8 + (1) * h12
  have e12 : y 12 = 0 := by
    apply mul_left_cancel₀ nz
    rw [mul_zero]
    linear_combination (-85/1692) * g0 + (-401/2256) * g1 + (-347/6768) * g2 + (-79/13536) * g3
  rw [e12] at g0 g1 g2
  have e0 : y 0 = 0 := by
    linear_combination (19/5056) * g0 + (23/15168) * g1 + (3/10112) * g2
  have e1 : y 1 = 0 := by
    linear_combination (289/1896) * g0 + (59/948) * g1 + (29/3792) * g2
  have e3 : y 3 = 0 := by
    linear_combination (-271/474) * g0 + (-209/948) * g1 + (-11/474) * g2
  have e2 : y 2 = 0 := by
    rw [e0,e1,e12] at h0
    linear_combination h0/8
  have e4 : y 4 = 0 := by
    rw [e0,e1,e3,e12,e2] at h1
    linear_combination h1/8
  have e5 : y 5 = 0 := by
    rw [e0,e1,e3,e12,e2] at h5
    linear_combination h5/2
  have e6 : y 6 = 0 := by
    rw [e0,e1,e3,e12,e2,e4,e5] at h2
    linear_combination h2/8
  have e7 : y 7 = 0 := by
    rw [e0,e3,e12,e2,e4,e5] at h6
    linear_combination h6/2
  have e8 : y 8 = 0 := by
    rw [e0,e1,e3,e12,e2,e4,e5,e6,e7] at h3
    linear_combination h3/8
  have e9 : y 9 = 0 := by
    rw [e0,e1,e3,e12,e2,e4,e5,e6,e7] at h7
    linear_combination h7/2
  have e10 : y 10 = 0 := by
    rw [e0,e1,e3,e12,e2,e4,e6,e7,e8,e9] at h4
    linear_combination h4/8
  have e11 : y 11 = 0 := by
    rw [e0,e1,e3,e12,e2,e4,e5,e6,e7,e8,e9] at h8
    linear_combination h8/2
  intro j
  fin_cases j
  · exact e0
  · exact e1
  · exact e2
  · exact e3
  · exact e4
  · exact e5
  · exact e6
  · exact e7
  · exact e8
  · exact e9
  · exact e10
  · exact e11
  · exact e12

end QSR.Integration.Ord.AxisField.Fast
