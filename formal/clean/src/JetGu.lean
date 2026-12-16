import OrbitGt

noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.HarmonicGu
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Time0s Time0t EndW0r FaceZ Spectrum0x PackT HarmonicGt
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 360000
set_option maxHeartbeats 900000000
set_option maxRecDepth 170000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m}

section Coordinates
variable {E : Type} [_root_.Field E]
noncomputable def slope (T x : E) := 2*x+2*T
noncomputable def wave (T x : E) := 1-2*T-x
noncomputable def base (N L A T J x : E) :=
  L-A*(x+(1-2*T)*J)/2-N*A*(cap T J x+x*wave T x)/4
noncomputable def baseD (N A T x : E) := -A/2-N*A*(3*wave T x-x)/4

noncomputable def tau0 (N L A T J x : E) :=
  (base N L A T J x * quad T J x+N*A*x*(x+T)*cap T J x/2)/2
noncomputable def tau1 (N L A T J x : E) :=
  (baseD N A T x * quad T J x+base N L A T J x * slope T x+
   N*A*((2*x+T)*cap T J x+2*x*(x+T)*wave T x)/2)/2
noncomputable def tau2 (N L A T J x : E) :=
  (N*A * quad T J x+2*baseD N A T x*slope T x+2*base N L A T J x+
   N*A*(2*cap T J x+4*(2*x+T)*wave T x-2*x*(x+T))/2)/2
noncomputable def vel0 (N T J x : E) := N*(quad T J x-(x+T)*slope T x)
noncomputable def vel1 (N T J x : E) :=
  N*(vel0 N T J x*cap T J x+N*(x+T)*wave T x*quad T J x)
noncomputable def velD (N T J x : E) :=
  N*(-2*N*(x+T)*cap T J x+2*vel0 N T J x*wave T x+N*wave T x*quad T J x-
      N*(x+T)*quad T J x+N*(x+T)*wave T x*slope T x)
noncomputable def vel2 (N T J x : E) :=
  N*(velD N T J x*quad T J x-2*vel1 N T J x*slope T x)
noncomputable def rot1 (N L A T J x : E) :=
  N*(tau1 N L A T J x*quad T J x-tau0 N L A T J x*slope T x)
noncomputable def rotD (N L A T J x : E) :=
  N*(tau2 N L A T J x*quad T J x-2*tau0 N L A T J x)
noncomputable def rot2 (N L A T J x : E) :=
  N*((rotD N L A T J x*quad T J x-2*rot1 N L A T J x*slope T x)*cap T J x+
      rot1 N L A T J x*wave T x*quad T J x)
end Coordinates

structure Rates (h : Ready u m) (N A T J x s : K) : Prop where
  k2 : 4*(realInclusion m.b)^2*U₀ h=A*quad T J x
  qs : s^2=realInclusion (m.a*m.b^3)*cap T J x
  qw : realInclusion m.b*W h*quad T J x=x*s
  qx : realInclusion m.b*X h*quad T J x=N*(x+T)*s
  qd : realInclusion m.b^2*δ (X h)*quad T J x^2=realInclusion (m.a*m.b^3)*vel1 N T J x
  qe : realInclusion m.b^3*δ (δ (X h))*quad T J x^3=realInclusion (m.a*m.b^3)*s*vel2 N T J x
  qt : realInclusion m.b*torque h*quad T J x=tau0 N (realInclusion (m.b*m.lam)) A T J x
  qf : realInclusion m.b^2*δ (torque h)*quad T J x^2=s*rot1 N (realInclusion (m.b*m.lam)) A T J x
  qj : realInclusion m.b^3*δ (δ (torque h))*quad T J x^3=
       realInclusion (m.a*m.b^3)*rot2 N (realInclusion (m.b*m.lam)) A T J x

end QSR.Integration.Ord.AxisField.Lower.HarmonicGu
