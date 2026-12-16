import FixedW2e
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 900000000
set_option maxRecDepth 190000

abbrev NR2f := List (ℕ × MonW2e)

noncomputable def dig2f (n j : ℕ) : ℕ := n / 16777216^j % 16777216

noncomputable def dot2f (u : MonW2e) (v : MonW2e → ℕ) : NR2f → ℕ :=
  @List.rec _ (fun _ => ℕ) 0 (fun z _ r => z.1 * v (u+z.2) + r)

noncomputable def cast2f (r : NR2f) : List (ZMod 101 × MonW2e) :=
  r.map fun z => ((z.1 : ZMod 101),z.2)

noncomputable def phi2f : Polynomial ℤ →+* ZMod 101 :=
  Polynomial.eval₂RingHom (Int.castRingHom (ZMod 101)) (1:ZMod 101)

end QSR.Integration.Ord.AxisField.Lower
