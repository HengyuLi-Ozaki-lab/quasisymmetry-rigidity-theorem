import Fits2j
import ReadG2j
import GapG2j
import EvalG2j
import WeightG2j
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 650000000
set_option maxRecDepth 190000
attribute [local instance] czW1f

variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {η : K}

theorem bridgeG2j (r : Remaining) (rows : FieldRows h r) (co : ConstantsIn O)
    (st : Reduces O (k h)⁻¹ 0) (g : Tangent69 h O η)
    (hw : W h ∈ O) (hu : U h ∈ O) (ht : η*k h^2 ∈ O)
    {σ : ℕ → K} (hσ : Fits2j h O r η σ) :
    Tiny134 O η (firstG2j (σ 2) (σ 3) (σ 4) (σ 1) (σ 14) (σ 5) (σ 6) (σ 7) (σ 8) (σ 10) (σ 11) (σ 12) (signForm2j.eval σ) (σ 15) (σ 16) (σ 17) (σ 18) +
      η*forceG2j (σ 2) (σ 3) (σ 4) (σ 1) (σ 14) (σ 5) (σ 6) (σ 7) (σ 8) (σ 10) (σ 11) (σ 12) (signForm2j.eval σ) (σ 15) (σ 16) (σ 17) (σ 18)) := by
  have a := tinyG2j r rows co st g hw hu ht
  rw [weightG2j] at a
  have q := hσ.side.sound gapG2j_checked
  rw [pow_zero,mul_one,hσ.at9,gapG2j,subHW1j_eval,mul_evalHW1j,
    add_evalHW1j,mul_evalHW1j,atom_evalHW1j,hσ.at9] at q
  have u := strip2j g.ne (l:=(firstFormG2j.eval σ)) (c:=(forceFormG2j.eval σ))
      (q:=(scaledFormG2j.eval σ)) (O:=O) (by
        rw [scaledFormG2j_eval,hσ.a,hσ.b,hσ.lam,hσ.w,hσ.t,hσ.c5,hσ.c6,hσ.c7,hσ.c8,
          hσ.x0,hσ.x1,hσ.x2,hσ.x3,hσ.v0,hσ.v1,hσ.v2,hσ.v3,hσ.at9]
        exact a) q
  rwa [firstFormG2j_eval,forceFormG2j_eval] at u

end QSR.Integration.Ord.AxisField.Lower
