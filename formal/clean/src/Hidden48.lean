import HiddenRows48
import Syzygy48

/-! The fixed-first-layer symbols on an unrestricted jet.
The two subtractions from J are kept separate. The first uses only
the indicated graded parts of the geometric coefficients. -/
noncomputable section
namespace QSR.Integration.Ord.AxisField.Fast
set_option maxHeartbeats 3200000
variable {F : Type} [Field F]

namespace Hidden
variable (z : Hidden F)

noncomputable def u : F × F :=
  (2*z.k1-2*z.a*z.k*z.j,z.k^3*(z.j1+z.b+z.a*z.j^2)-z.a/z.k)
noncomputable def v : F × F := (2*z.k2,z.k^3*z.j2)
noncomputable def w : F × F := (2*z.k3,z.k^3*z.j3)
noncomputable def p : F × F := (2*z.k4,z.k^3*z.j4)
noncomputable def q : F × F := (2*z.k5,z.k^3*z.j5)

noncomputable def c2 : F := 7*z.j1*z.k^2/(6*z.a)
noncomputable def c1 : F := 2*z.j2*z.k^2/z.a
noncomputable def c0 : F := z.j3*z.k^2/z.a

noncomputable def p5 : F :=
  (4*z.j^2*z.a*z.k^4-2*z.a+3*z.b*z.k^4-z.k^2*z.lam)/(2*z.a*z.k^2)
noncomputable def h5 : F := z.j/z.a
noncomputable def G : F := z.Jc-z.p5*z.D2P-z.h5*z.DH
noncomputable def Ht : F := z.H+z.a*z.j*z.k^2*z.DP/6
noncomputable def DHt : F := z.DH+z.a*z.j*z.k^2*z.D2P/6

end Hidden

variable [CharZero F] (z : Hidden F) (ha : z.a ≠ 0) (hk : z.k ≠ 0)
include ha hk

theorem hidden_reduction :
    z.J-z.c2*z.D2P-z.c1*z.DP-z.c0*z.P = z.Jc := by
  unfold Hidden.J Hidden.Jc Hidden.c2 Hidden.c1 Hidden.c0 Hidden.D2P Hidden.DP Hidden.P
  field_simp (config := {maxDischargeDepth := 120})
  ring

theorem hidden_four :
    z.G = 2/(z.a*z.k^4)*hidden z.v z.w z.p := by
  unfold Hidden.G Hidden.Jc Hidden.p5 Hidden.h5 Hidden.D2P Hidden.DH
  simp only [hidden,inner2,Hidden.v,Hidden.w,Hidden.p]
  field_simp (config := {maxDischargeDepth := 120})
  ring

theorem hidden_symbols :
    z.P = 2/(z.a*z.k^2)*radial z.u z.v z.w ∧
    z.Ht = 1/z.k^2*angular z.u z.v z.w z.p ∧
    z.J-z.c2*z.D2P-z.c1*z.DP-z.c0*z.P = z.Jc ∧
    z.G = 2/(z.a*z.k^4)*hidden z.v z.w z.p := by
  refine ⟨?_,?_,hidden_reduction z ha hk,hidden_four z ha hk⟩
  · simp only [Hidden.P,radial,inner2,Hidden.u,Hidden.v,Hidden.w]
    field_simp (config := {maxDischargeDepth := 120})
    ring
  · simp only [Hidden.Ht,Hidden.H,Hidden.DP,angular,wedge2,Hidden.u,Hidden.v,Hidden.w,Hidden.p]
    field_simp (config := {maxDischargeDepth := 120})
    ring

theorem hidden_rates :
    z.DP = 2/(z.a*z.k^2)*radial1 z.u z.v z.w z.p ∧
    z.D2P = 2/(z.a*z.k^2)*radial2 z.u z.v z.w z.p z.q ∧
    z.DHt = 1/z.k^2*angular1 z.u z.v z.p z.q := by
  refine ⟨?_,?_,?_⟩
  · simp only [Hidden.DP,radial1,inner2,Hidden.u,Hidden.v,Hidden.w,Hidden.p]
    field_simp (config := {maxDischargeDepth := 120})
    ring
  · simp only [Hidden.D2P,radial2,inner2,Hidden.u,Hidden.v,Hidden.w,Hidden.p,Hidden.q]
    field_simp (config := {maxDischargeDepth := 120})
    ring
  · simp only [Hidden.DHt,Hidden.DH,Hidden.D2P,angular1,wedge2,Hidden.u,Hidden.v,Hidden.p,Hidden.q]
    field_simp (config := {maxDischargeDepth := 120})
    ring

end QSR.Integration.Ord.AxisField.Fast
