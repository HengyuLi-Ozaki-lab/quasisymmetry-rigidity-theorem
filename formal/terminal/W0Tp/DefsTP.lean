import FinalTK
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast PackT
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 720000000
set_option maxRecDepth 200000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {e : K}
namespace CommonTP
open FaceZ





noncomputable def polyH0 {F : Type} [Field F] (a b l K0 r m2 f2 t : F) :=
  -18*K0*a^2 + 9*a^2*b*l^2 + 448*a^2*t + 230*a^2*l - 36*a*b*l*r + 144*a*f2 - 576*a*m2 - 496*a*r + 36*b*r^2

noncomputable def polyG0 {F : Type} [Field F] (a b l K0 r m0 m2 n t : F) :=
  5184*K0*a^2*b^2 + 1152*K0*a*t - 1440*K0*a*l + 1215*a^2*b^3*l^2 - 5400*a^2*b^2*l - 10368*a^2*b*m0 + 1840*a^2*b - 4860*a*b^3*l*r - 10368*a*b^2*m2 + 432*a*b^2*r + 8000*a*t^2 - 6272*a*t*l + 1632*a*l^2 + 576*a*n + 4860*b^3*r^2

noncomputable def polyF0 {F : Type} [Field F] (a b l r t : F) :=
  -2673*a*b^2*l + 7524*a*b + 5346*b^2*r - 1048*t^2 - 992*t*l

def GF0 (m : Mark Ω B Ψ) (r : Remaining) (t : ℝ) : Prop :=
  polyH0 m.a m.b m.lam r.K₀ (r.p₂ 2) (r.m₂ 2) (r.f₃ 2) t=0 ∧
  polyG0 m.a m.b m.lam r.K₀ (r.p₂ 2) (r.m₂ 0) (r.m₂ 2) r.n₂ t=0 ∧
  polyF0 m.a m.b m.lam (r.p₂ 2) t=0

noncomputable def polyH1 {F : Type} [Field F] (a b l K0 r m2 f2 t : F) :=
  -1166*K0*a^2 + 583*a^2*b*l^2 + 138432*a^2*t - 97862*a^2*l - 2332*a*b*l*r + 9328*a*f2 - 37312*a*m2 + 12528*a*r + 2332*b*r^2

noncomputable def polyG1 {F : Type} [Field F] (a b l K0 r m0 m2 n t : F) :=
  15292285888*K0*a^2*b^2 - 262303360*K0*a*t + 327879200*K0*a*l + 3584129505*a^2*b^3*l^2 - 10930895536*a^2*b^2*l - 30584571776*a^2*b*m0 + 115351510768*a^2*b - 14336518020*a*b^3*l*r - 30584571776*a*b^2*m2 - 8722780704*a*b^2*r - 4915955520*a*t^2 + 7065448320*a*t*l - 3008727520*a*l^2 - 131151680*a*n + 14336518020*b^3*r^2

noncomputable def polyF1 {F : Type} [Field F] (a b l r t : F) :=
  -29800045*a*b^2*l + 179746692*a*b + 59600090*b^2*r - 99436170*t^2 + 44848220*t*l

def GF1 (m : Mark Ω B Ψ) (r : Remaining) (t : ℝ) : Prop :=
  polyH1 m.a m.b m.lam r.K₀ (r.p₂ 2) (r.m₂ 2) (r.f₃ 2) t=0 ∧
  polyG1 m.a m.b m.lam r.K₀ (r.p₂ 2) (r.m₂ 0) (r.m₂ 2) r.n₂ t=0 ∧
  polyF1 m.a m.b m.lam (r.p₂ 2) t=0

end CommonTP
end QSR.Integration.Ord.AxisField.Lower
