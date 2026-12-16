import Sequence34

/-! Six scalar sequences of the quadratic position. The zeroth derivative
of the pure binormal slot alone contains the radial term. -/
noncomputable section
namespace QSR.Integration.Ord.AxisField.Third
open QSR.Target QSR.LocalJet
set_option synthInstance.maxHeartbeats 250000
set_option maxHeartbeats 2000000
attribute [local instance] axisModule subModuleSelf subModuleBase
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable (h : Ready u m) (r : Remaining) (f : Fiber δ (k h) (j h))

def amp := (fr h r).a/(8*k h^5)
def tilt := j h*k h^2

def QU0 (n : ℕ) := amp h r*((1-tilt h^2)*Xlead h r (n+1) - 2*tilt h*Ylead h r (n+1))
def QU1 (n : ℕ) := amp h r*(-2*k h^2*(tilt h*Xlead h r (n+1) + Ylead h r (n+1)))
def QU2 (n : ℕ) := amp h r*(-k h^4*Xlead h r (n+1))
def QH (n : ℕ) := amp h r*((tilt h^2-1)*Ylead h r (n+1) - 2*tilt h*Xlead h r (n+1) +
    (if n=0 then f.s else 0))
def QV0 (n : ℕ) := amp h r*(2*k h^2*(tilt h*Ylead h r (n+1) - Xlead h r (n+1)))
def QV1 (n : ℕ) := amp h r*(k h^4*Ylead h r (n+1))

structure QuadSeq : Prop where
  u0 : f.Seq 0 ((q h r).u 0 ()) (QU0 h r)
  u1 : f.Seq 0 ((q h r).u 1 ()) (QU1 h r)
  u2 : f.Seq 0 ((q h r).u 2 ()) (QU2 h r)
  pure : f.Seq 0 ((q h r).h ()) (QH h r f)
  v0 : f.Seq 0 ((q h r).v 0 ()) (QV0 h r)
  v1 : f.Seq 0 ((q h r).v 1 ()) (QV1 h r)

end QSR.Integration.Ord.AxisField.Third
