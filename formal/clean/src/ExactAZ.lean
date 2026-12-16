import DefsAZ
import ReadAR
import PhysicalAR
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.ThirdAZ
open QSR.Target QSR.LocalJet Third IsLocalRing Fast First2x First2z Force2aa CubicI ShiftedAH MixedAK
open PackT PackT.U2 PackT.U2.GenI
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 650000000
set_option maxRecDepth 170000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {η : K} {co : ConstantsIn O}
variable {v t p c q e Q w n b M : ResidueField O} {s : ℂ}
open TestAL JointAR RawAP StationAV



variable {F : Type} [_root_.Field F] [CharZero F]
variable {e p z E y Q M U t w L J x y₀ X Y mu m f g m3 f3 g3 d q a2 b2 : F}

noncomputable def movedB (z e X Y a2 b2 mu m m3 h0 f f3 g3 q : F) :=
  (-g3+(12*b2-58*a2+18*X^2)*mu+(12*Y-58*X+18*e*X^2)*m+
    (-182+e*(12*Y-58*X+18*e*X^2))*m3-6*a2*h0-6*X*f-(40+6*e*X)*f3+(6*z+56)*q)/6

theorem quotient (ne : e≠0) {u v k : F} :
    (u-v-e*k)/e^2=((u-v)/e-k)/e := by
  rw [sq,←div_div,sub_div,mul_div_cancel_left₀ _ ne]

theorem expand (ne : e≠0) {u v k b : F} (r : (u-v-e*k)/e^2=b) :
    u=v+e*(k+e*b) := by
  rw [div_eq_iff (pow_ne_zero 2 ne)] at r
  linear_combination r

theorem nextQ (ne : e≠0) {μ μ₁ q₀ q₁ m₂ r h3 md₃ u v w n : F}
    (rh : (2*u-v-(n+4)*w)/e-(2*q₀-μ₁-(n+4)*μ)-e*r=e^2*h3)
    (rm : w/e-μ-e*m₂=e^2*m3)
    (rd : v/e-μ₁-e*d=e^2*md₃)
    (ef : 2*q₁=r+d+(n+4)*m₂) :
    (u/e-q₀-e*q₁)/e^2=q3 h3 md₃ n m3 := by
  unfold q3
  rw [div_eq_iff (pow_ne_zero _ ne)]
  linear_combination (rh+rd+(n+4)*rm-e*ef)/2

theorem moveB (ne : e≠0)
    (ex : X=x+e*a2) (ey : Y=y₀+e*b2) {q₀ : F} :
    (flowB z t w L X Y (m+e*m3) (f+e*f3) (g+e*g3) (q₀+e*q) e -
      corrB z t w L x y₀ m f g q₀)/e =
      movedB z e X Y a2 b2 (ShiftedAH.mu z t w L) m m3 (MixedAK.h0 z t w L) f f3 g3 q := by
  rw [div_eq_iff ne,ex,ey]
  unfold movedB flowB corrB
  ring

theorem nextB (ne : e≠0)
    (px : p= -2+e*X) (vy : y=e*Y) (ex : X=x+e*a2) (ey : Y=y₀+e*b2)
    (pm : (eqM2g p z E M/e-ShiftedAH.mu z t w L-e*m)/e^2=m3)
    (hh : (rawH p z E y Q M U/e-MixedAK.h0 z t w L-e*f)/e^2=f3)
    (hg : (rawG p z E y Q M U/e-MixedAK.b0 z t w L J-e*g)/e^2=g3)
    {q₀ : F} (hq : (eqQ2g p z E y Q/e-qu z t-e*q₀)/e^2=q) :
    (eqB2g p z E y/e-bu z t w L J-e*corrB z t w L x y₀ m f g q₀)/e^2 =
      movedB z e X Y a2 b2 (ShiftedAH.mu z t w L) m m3 (MixedAK.h0 z t w L) f f3 g3 q := by
  rw [quotient ne,JointAR.cutG ne px vy (expand ne pm) (expand ne hh) (expand ne hg) (expand ne hq)]
  exact moveB ne ex ey

end QSR.Integration.Ord.AxisField.Lower.ThirdAZ
