import GlintCheckTP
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





open Time0s Time0t EndW0r CommonTB CommonTL
open CommonTF (Clock frame_x act)
variable {r : Remaining} {E ρ x : K} {χ : ℂ}
variable {d v y : ResidueField O} {p : Panel h O ρ d}
open CommonTM
theorem glintEval (σ : ℕ→K) (f g h i : Expr68) :
    (Expr68.add (.add (.add f (.mul (.atom 0) g))
    (.mul (.pow (.atom 0) 2) h)) (.mul (.pow (.atom 0) 3) i)).read σ=
      f.read σ+(σ 0)*g.read σ+
      (σ 0)^2*h.read σ+(σ 0)^3*i.read σ := by rfl

theorem actualPackGlint (s : Site h r O χ) :
    mainG.read (inputs h r (eps h))=
      eqOriginGlint.read (secondSlots h r χ)+(eps h)*eqRelGlint.read (secondSlots h r χ)+
      (eps h)^2*eqGlint.read (secondSlots h r χ)+(eps h)^3*eqTailGlint.read (secondSlots h r χ) := by
  exact (congrArg (fun ρ : ℕ→K => mainG.read ρ) (secondMatch s)).trans
    ((expr_equal68 (secondSlots h r χ) secondSrc mainG packGlint checkGlint).trans
      (show packGlint.read (secondSlots h r χ)=_ from glintEval (secondSlots h r χ) eqOriginGlint eqRelGlint eqGlint eqTailGlint))



end CommonTP
end QSR.Integration.Ord.AxisField.Lower
