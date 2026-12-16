import JointCases156
noncomputable section

namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 1600000
set_option maxRecDepth 9000
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable (h : Ready u m) (r : Remaining)

/-- The first 41 positions are unchanged. Use 41 for W, 42..51 for X,
and 52..61 for the actual torsion and its first nine derivatives. -/
noncomputable def symbolW0q (n : ℕ) : K :=
  if n < 41 then FourN.symbolW0n h r n else
  if n = 41 then W h else
  if n < 52 then δ^[n-42] (X h) else
  if n < 62 then δ^[n-52] (inc (torsion h)) else
  0

noncomputable def readW0q : Term55 → K :=
  @Term55.rec (fun _ => K) (symbolW0q h r) (fun n => (n:K))
    (fun _ _ a b => a+b) (fun _ _ a b => a*b) (fun _ a => -a)
    (fun _ a => a⁻¹) (fun _ a => δ a)
    (fun _ _ a b => a-b) (fun _ _ a b => a/b) (fun _ n a => a^n)

theorem symbolW0q_prior (n : ℕ) (hn : n < 41) :
    symbolW0q h r n = FourN.symbolW0n h r n := if_pos hn

end QSR.Integration.Ord.AxisField.Lower
