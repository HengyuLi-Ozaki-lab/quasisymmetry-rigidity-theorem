import StepsW4f
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 1600000000
set_option maxRecDepth 230000

namespace Drift4d

variable {O : ValuationSubring K} {M : IntermediateField ℂ K}
variable {r s X Y Z F : K}

theorem shifts (c : Transport4c.Clock O M r) (mf : F ∈ M)
    (x : Phase O M r s 0 X) (y : Phase O M r s (-1) Y) (z : Phase O M r s 1 Z)
    (p : Tiny134 O s (F-(X+Y+Z))) :
    Tiny134 O s (D r F-(Z-Y)) ∧ Tiny134 O s (D r (D r F)-(Z+Y)) ∧
    Tiny134 O s (D r (D r (D r F))-D r F) := by
  have dd {b : K} (mb : b ∈ M) (e : Tiny134 O s b) : Tiny134 O s (D r b) :=
    c.small _ mb _ e
  have dm {b : K} (mb : b ∈ M) : D r b ∈ M := mul_mem c.mr (c.closed _ mb)
  have e := dd (sub_mem mf (add_mem (add_mem x.1 y.1) z.1)) p
  rw [map_sub,map_add,map_add] at e
  have e₁ : Tiny134 O s (D r F-(Z-Y)) := by
    convert e.add ((x.2.2.add y.2.2).add z.2.2) using 1
    push_cast
    ring
  have d := dd (sub_mem (dm mf) (sub_mem z.1 y.1)) e₁
  rw [map_sub,map_sub] at d
  have e₂ : Tiny134 O s (D r (D r F)-(Z+Y)) := by
    convert d.add (z.2.2.sub y.2.2) using 1
    push_cast
    ring
  have f := dd (sub_mem (dm (dm mf)) (add_mem z.1 y.1)) e₂
  rw [map_sub,map_add] at f
  refine ⟨e₁,e₂,?_⟩
  convert (f.add (z.2.2.add y.2.2)).sub e₁ using 1
  push_cast
  ring

end Drift4d
end QSR.Integration.Ord.AxisField.Lower

