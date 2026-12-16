import ModelAR

noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.PivotBC
open QSR.Target QSR.LocalJet Third IsLocalRing Fast
attribute [local instance] axisModule subModuleSelf subModuleBase
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}

def Pinned (h : Ready u m) (O : ValuationSubring K) (η z : K)
    (a c R S k h₁ : ResidueField O) : Prop :=
  ∃ Y c₁ d d₁ : ResidueField O,
    Reduces O ((z-2)/η) Y ∧
    Pair74 h O η 1 Y (-4*Y+a) ∧
    Pair74 h O η 1 c c₁ ∧
    4*d=c₁+10*c-S+4*R ∧
    Pair74 h O η 1 d d₁ ∧
    h₁*Y=d₁-2*d+9*c+9*R-k

end QSR.Integration.Ord.AxisField.Lower.PivotBC
