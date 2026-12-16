import Assembly34

/-! Real polynomial expressions from the two coefficients of the
complex cubic. The slot of Y-power zero in the binormal is separate. -/
noncomputable section
namespace QSR.Integration.Ord.AxisField.Third
open QSR.Target QSR.LocalJet
set_option synthInstance.maxHeartbeats 240000
set_option maxHeartbeats 2100000
attribute [local instance] axisModule subModuleSelf subModuleBase
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable (h : Ready u m) (r : Remaining) (f : Fiber δ (k h) (j h))

def re3 (k c X Z : K) (i : Fin 4) : K :=
  ![(1-3*c^2)*X+(c^3-3*c)*Z, 3*k^2*(-2*c*X+(c^2-1)*Z),
    3*k^4*(-X+c*Z), k^6*Z] i

def im3 (k c X Z : K) (i : Fin 3) : K :=
  ![3*k^2*((1-c^2)*X-2*c*Z), 3*k^4*(-c*X-Z), -k^6*X] i

def CT (i : Fin 4) (n : ℕ) := -((fr h r).a/(24*k h^6))*
  re3 (k h) (tilt h) (Xlead h r (n+2)) (Ylead h r (n+2)) i
def CU (i : Fin 4) (n : ℕ) := -((fr h r).a/(24*k h^7))*
  re3 (k h) (tilt h) (Xlead h r (n+3)) (Ylead h r (n+3)) i
def CV (i : Fin 3) (n : ℕ) := (fr h r).a/(24*k h^7)*
  im3 (k h) (tilt h) (Xlead h r (n+3)) (Ylead h r (n+3)) i

def TangentSeq : Prop := ∀ i, f.Seq 1 ((p h r).t i ()) (CT h r i)
def NormalSeq : Prop := ∀ i, f.Seq 2 ((p h r).u i ()) (CU h r i)
def TailSeq : Prop := ∀ i, f.Seq 2 ((p h r).v i ()) (CV h r i)

end QSR.Integration.Ord.AxisField.Third
