import OuterBB
import OctRowsBB
import DeepGAS
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.OriginAS
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack First2x First2z Force2aa
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 180000000
set_option maxRecDepth 85000
attribute [local instance] czW1f

open OriginAG
set_option maxHeartbeats 6200000000
set_option maxRecDepth 255000

open CutBB

noncomputable def bigG : Form65 :=
  .mul (.lit 34992) (mapForm substJet deepRawG)
noncomputable def leadG : Form65 :=
  .mul (.lit 2) factorG
noncomputable def tape8G : Tape :=
  .add (.add (.add (.pair octGD gap8D) (.pair octGM gap8M))
    (.add (.pair octGQ gap8Q) (.pair octGY gap8Y))) (.term z8G)

theorem check8G : verify 8 5 1 bigG leadG tape8G=true := by decide +kernel

theorem test8G {O : ValuationSubring K} {σ : ℕ → K} {ρ : K}
    (c : CutBB.At O σ ρ) (l : Stage O (ρ^2) σ) :
    ∃ z : K, Tiny134 O (σ 9*(ρ^2)^4) (34992*(mapForm substJet deepRawG).eval σ-
      2*(factorG.eval σ*z)) ∧ Tiny134 O ((ρ^2)^4) (combo8G.eval σ-z) := by
  obtain ⟨p,q⟩ := c.pull l check8G
  refine ⟨(tape8G.read 8).body.meaning σ,?_,?_⟩
  · rw [pow_one,pow_succ (ρ^2) 4,mul_comm ((ρ^2)^4),←mul_assoc,
      div_mul_cancel₀ _ l.frame.nr,bigG,leadG,mul_evalHW1j,mul_evalHW1j,lit_evalHW1j,
      lit_evalHW1j,Int.cast_ofNat,Int.cast_ofNat,mul_assoc (2:K)] at p
    exact p
  · rw [←pow_mul]
    exact q

end QSR.Integration.Ord.AxisField.Lower.OriginAS
