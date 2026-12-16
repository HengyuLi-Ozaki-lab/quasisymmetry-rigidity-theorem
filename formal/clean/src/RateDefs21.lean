import BandTransport18

/-! Unoriented flux coordinate. The commutator convention is
variation X Y = DY X − DX Y. All scalar rates use the original physical
generator u and the original flux ψ. -/
noncomputable section
namespace QSR.DC.Rate
open QSR.LocalJet QSR.Target QSR.Rotation QSR.RotationVariation
open QSR.TokamakMeridionalObstruction

def g (B : Target.Field) (p : Scalar) := act B (totalPressure p B)
def j (B : Target.Field) (p ψ : Scalar) := act (fluxNormal ψ) (totalPressure p B)
def e (u : Target.Field) (ψ : Scalar) (x : V) :=
  dualB u ψ x (RotationVariation.variation u (fluxNormal ψ) x)
def D (B : Target.Field) (p ψ : Scalar) (x : V) := g B p x / j B p ψ x
def k (u : Target.Field) (ψ : Scalar) (a o x : V) := dualB u ψ x (K a o x)
def δ (ψ : Scalar) (a o : V) := act (K a o) ψ
def n (B u : Target.Field) (p ψ : Scalar) (a o x : V) := D B p ψ x * k u ψ a o x
def S (B : Target.Field) (p ψ : Scalar) (a o x : V) :=
  2 * (B x ⬝ᵥ corrected (K a o) B p x) / j B p ψ x

end QSR.DC.Rate
