import Strip2l
import ReadH2l
import GapH2l
import EvalH2l
import WeightH2l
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

theorem bridgeH2l (r : Remaining) (rows : FieldRows h r) (co : ConstantsIn O)
    (st : Reduces O (k h)⁻¹ 0) (g : Tangent69 h O η)
    (hw : W h ∈ O) (hu : U h ∈ O) (ht : η*k h^2 ∈ O)
    {σ : ℕ → K} (hσ : Fits2j h O r η σ) :
    Tiny134 O (η^2) (2*(firstH2j (σ 2) (σ 3) (σ 4) (σ 1) (σ 14) (σ 5) (σ 6) (σ 7) (σ 8) (σ 10) (σ 11) (σ 12) (signForm2j.eval σ) (σ 15) (σ 16) (σ 17) (σ 18) +
      η*forceH2j (σ 2) (σ 3) (σ 4) (σ 1) (σ 14) (σ 5) (σ 6) (σ 7) (σ 8) (σ 10) (σ 11) (σ 12) (signForm2j.eval σ) (σ 15) (σ 16) (σ 17) (σ 18))+η^2*thirdH2l (σ 2) (σ 3) (σ 4) (σ 1) (σ 14) (σ 5) (σ 6) (σ 7) (σ 8) (σ 10) (σ 11) (σ 12) (signForm2j.eval σ) (σ 15) (σ 16) (σ 17) (σ 18) (σ 19) (σ 20) (σ 21)) := by
  have a := tinyH2l r rows co st g hw hu ht
  rw [weightH2l] at a
  have q := hσ.side.sound gapH2l_checked
  rw [pow_zero,mul_one,hσ.at9,gapH2l,subHW1j_eval,mul_evalHW1j,atom_evalHW1j,
    hσ.at9,add_evalHW1j,mul_evalHW1j,lit_evalHW1j,Int.cast_ofNat,add_evalHW1j,
    mul_evalHW1j,atom_evalHW1j,hσ.at9,mul_evalHW1j,powHW1j_eval,atom_evalHW1j,hσ.at9] at q
  have u := strip2l g.ne (q:=(scaledFormH2l.eval σ)) (O:=O) (by
        rw [scaledFormH2l_eval,hσ.a,hσ.b,hσ.lam,hσ.w,hσ.t,hσ.c5,hσ.c6,hσ.c7,hσ.c8,
          hσ.x0,hσ.x1,hσ.x2,hσ.x3,hσ.v0,hσ.v1,hσ.v2,hσ.v3,hσ.at9]
        exact a) q
  rwa [firstFormH2j_eval,forceFormH2j_eval,thirdFormH2l_eval] at u

end QSR.Integration.Ord.AxisField.Lower
