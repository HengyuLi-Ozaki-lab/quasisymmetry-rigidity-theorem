import AnchorBF
import DefectsBE
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.OriginAS
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack First2x First2z Force2aa OriginAG
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 6200000000
set_option maxRecDepth 255000
attribute [local instance] czW1f
namespace CornerBJ
open CornerBF ZeroBE CutBB

structure Jet where
  base : Form65
  lin : Form65
  quad : Form65

noncomputable def Jet.add (p q : Jet) : Jet :=
  ⟨.add p.base q.base, .add p.lin q.lin, .add p.quad q.quad⟩

noncomputable def Jet.mul (p q : Jet) : Jet :=
  ⟨.mul p.base q.base, .add (.mul p.lin q.base) (.mul p.base q.lin),
   .add (.mul p.base q.quad) (.add (.mul p.lin q.lin) (.mul p.quad q.base))⟩

noncomputable def rII : Form65 := .mul (.lit 2) coreY
noncomputable def active (j : ℕ) : Bool := decide (j=9 ∨ j=10 ∨ j=11 ∨ j=12 ∨ j=15 ∨ j=16 ∨ j=17)
noncomputable def anchorII (j : ℕ) : Form65 :=
  if j=10 then rII
  else if j=11 then .mul (.lit (-1)) (powHW1j rII 2)
  else if j=15 then .add (.mul (.lit (-4)) (powHW1j rII 2)) (.mul (.lit 2) (powHW1j rII 3))
  else if active j then .lit 0 else .atom j
noncomputable def variation (j : ℕ) : Form65 := if active j then .atom j else .lit 0
noncomputable def jet : Form65 → Jet :=
  @Form65.rec (fun _ => Jet) (fun z => ⟨.lit z,.lit 0,.lit 0⟩)
    (fun j => ⟨anchorII j,variation j,.lit 0⟩) (fun _ _ a b => a.add b) (fun _ _ a b => a.mul b)
noncomputable def through1 (p : Form65) := exactBF (jet p).base && exactBF (jet p).lin
noncomputable def through2 (p : Form65) := through1 p && exactBF (jet p).quad
noncomputable def curve (ω : ℕ → K) (t : K) (j : ℕ) :=
  (anchorII j).eval ω + t*(variation j).eval ω

end CornerBJ
end QSR.Integration.Ord.AxisField.Lower.OriginAS
