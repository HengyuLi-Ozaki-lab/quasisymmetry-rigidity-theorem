import RegFinal
noncomputable section
namespace QSR.Integration.Ord.Lead
open scoped ContDiff

def nullSecond : SecondModel := fun _ _ _ _ => ⟨fun _ => 0,fun _ _ => contDiffAt_const⟩
def firstModel (c : Coeff) (r : Remaining) := model nullSecond c.a c.b c.l r

def Wfun (c : Coeff) (r : Remaining) (x : Jet) :=
  fderiv ℝ (baseG c) x.1 (lowRate x) +
    k x.1 * d x.1 * (firstModel c r).rowR x / 3 + cg c r 0 x

def Hfun (c : Coeff) (r : Remaining) (x : Jet) (z : Pair) :=
  formalD z (Wfun c r) x + k x.1 * d x.1 * rOne (firstModel c r) x z / 3 + cy c r z x

def lowerH (c : Coeff) (r : Remaining) (x : Jet) := Hfun c r x 0
end QSR.Integration.Ord.Lead
