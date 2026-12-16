import Assembly60
/-! The first general polynomial, with no constraint on the radial coordinate. -/
noncomputable section
namespace QSR.Integration.Ord.AxisField.Fast
open QSR.Target QSR.LocalJet Third IsLocalRing Lower Lower.Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 11000000
set_option maxRecDepth 9000

variable {F : Type} [Field F]

def G61 (z w r v t : F) : Prop :=
  16*r^4*w^2 - 68*r^3*w^2*z + 4*r^2*v^2*w^2 + 108*r^2*w^2*z^2 - 4*r*t*v*w -
  21*r*v^2*w^2*z + 12*r*w^2*z^3 + t^2 + 11*t*v*w*z + 27*v^2*w^2*z^2 - 100*w^2*z^4 = 0

def Angular61 (z w r v i t j4 : F) : Prop :=
  2*((z+r)*t-v*i+j4)+(12*z^2*w*v+30*z*w*v*r+12*z*t)=0

theorem reduce61 [CharZero F] {a b l z w r v t i A J : F} (nz : a ≠ 0)
    (p : FirstRow z w r v i) (q : SecondRow z w r v i t 1 A)
    (ang : Angular61 z w r v i t J) (g : norm57 1 0 a b l 1 r i A v t J z w = 0) :
    G61 z w r v t := by
  unfold FirstRow at p
  unfold SecondRow at q
  unfold Angular61 at ang
  have hj : J = v*i-(z+r)*t-(6*z^2*w*v+15*z*w*v*r+6*z*t) := by
    linear_combination ang/2
  have ha : A = -(-160*z^3*w+328*z^2*r*w-72*z*i-128*z*r^2*w+
      20*z*v^2*w+24*i*r+6*t*v)/8 := by linear_combination q/8
  have hi : i = -w*(8*r^2-56*r*z+2*v^2+40*z^2)/8 := by linear_combination p/8
  rw [ha,hj,hi] at g
  unfold norm57 at g
  unfold G61
  apply mul_left_cancel₀ nz
  rw [mul_zero]
  linear_combination g/6

theorem finite61 [CharZero F] {z r v : F} (g : G61 z 0 r v 1) : False := by
  unfold G61 at g
  norm_num at g

end QSR.Integration.Ord.AxisField.Fast
