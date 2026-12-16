import Limit63
import TopP763
noncomputable section
namespace QSR.Integration.Ord.AxisField.Fast
open QSR.Target QSR.LocalJet Third IsLocalRing Lower Lower.Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 48000000
set_option maxRecDepth 9000

variable {F : Type} [Field F] [CharZero F]

theorem eliminate63 {a b l z r v t i A J X Y Z W U : F} (nz : a ≠ 0)
    (fi : FirstRow z 1 r v i) (se : SecondRow z 1 r v i t 1 A)
    (ang : Angular61 z 1 r v i t J)
    (x : 8*X+normP5 1 1 r i A v t J z=0)
    (y : 2*Y+normH5 1 1 r i A v t J z=0)
    (u : 8*Z+normP6 1 1 r i A X v t J Y z=0)
    (w : 2*W+normH6 1 1 r i A X v t J Y z=0)
    (p : 8*U+normP7 1 1 r i A X Z v t J Y W z=0)
    (hi : limit63_2 a b l z r v t i A J X Y Z W U = 0) : DDB62 z 1 r v t := by
  have hu : U = -(normP7 1 1 r i A X Z v t J Y W z)/8 := by linear_combination p/8
  have hw : W = -(normH6 1 1 r i A X v t J Y z)/2 := by linear_combination w/2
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
  rw [hu,hz,hw,hx,hy,ha,hj,hk] at hi
  unfold limit63_2 normP7 normH6 normP6 normP5 normH5 at hi
  unfold DDB62
  apply mul_left_cancel₀ nz
  rw [mul_zero]
  linear_combination 2*hi/3

end QSR.Integration.Ord.AxisField.Fast
