import Rows62
import Level62_0
import Level62_1
noncomputable section
namespace QSR.Integration.Ord.AxisField.Fast
open QSR.Target QSR.LocalJet Third IsLocalRing Lower Lower.Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 28000000
set_option maxRecDepth 9000

variable {F : Type} [Field F] [CharZero F]

theorem eliminate62 {a b l z r v t i A J X Y Z : F} (nz : a ≠ 0)
    (fi : FirstRow z 1 r v i) (se : SecondRow z 1 r v i t 1 A)
    (ang : Angular61 z 1 r v i t J)
    (x : 8*X+normP5 1 1 r i A v t J z=0)
    (y : 2*Y+normH5 1 1 r i A v t J z=0)
    (u : 8*Z+normP6 1 1 r i A X v t J Y z=0)
    (lo : limit62_0 a b l z r v t i A J X = 0)
    (hi : limit62_1 a b l z r v t i A J X Y Z = 0) :
    B62 z 1 r v t ∧ DB62 z 1 r v t := by
  have hz : Z = -(normP6 1 1 r i A X v t J Y z)/8 := by linear_combination u/8
  have hx : X = -(normP5 1 1 r i A v t J z)/8 := by linear_combination x/8
  have hy : Y = -(normH5 1 1 r i A v t J z)/2 := by linear_combination y/2
  unfold FirstRow at fi
  unfold SecondRow at se
  unfold Angular61 at ang
  have hj : J = v*i-(z+r)*t-(6*z^2*v+15*z*v*r+6*z*t) := by
    linear_combination ang/2
  have ha : A = -(-160*z^3+328*z^2*r-72*z*i-128*z*r^2+
      20*z*v^2+24*i*r+6*t*v)/8 := by linear_combination se/8
  have hk : i = -(8*r^2-56*r*z+2*v^2+40*z^2)/8 := by linear_combination fi/8
  constructor
  · rw [hx,ha,hj,hk] at lo
    unfold limit62_0 normP5 at lo
    unfold B62
    apply mul_left_cancel₀ nz
    rw [mul_zero]
    linear_combination lo/6
  · rw [hz,hx,hy,ha,hj,hk] at hi
    unfold limit62_1 normP6 normP5 normH5 at hi
    unfold DB62
    apply mul_left_cancel₀ nz
    rw [mul_zero]
    linear_combination hi/6

end QSR.Integration.Ord.AxisField.Fast
