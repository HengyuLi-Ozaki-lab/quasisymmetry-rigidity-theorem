import CheckChunks2iK
import Rules2iK
import Eval2iK
import Data2iD
noncomputable section
namespace QSR.Integration.RankI
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 2200000000
set_option maxRecDepth 300000

namespace Compact
open QSR.Integration.Ord.AxisField.Lower

theorem reject : Reject2iD := by
  intro F inst cz alg p t m h tr nt ne v0 v1 v2 v3
  have ops : Ops p := ⟨fun a b => a.add b,fun a b => a.mul b,
    Lift.lit p,Lift.indet p,fun a => a.cancel⟩
  have e0 : evalG p t m h g0 = G0_2i p t m h := by rfl
  have e1 : evalG p t m h g1 = G1_2i p t m h := by rfl
  have e2 : evalG p t m h g2 = G2_2i p t m h := by rfl
  have e3 : evalG p t m h g3 = G3_2i p t m h := by rfl
  obtain ⟨nd,eq⟩ := sound ops t m h checked
    (e0.trans v0) (e1.trans v1) (e2.trans v2) (e3.trans v3)
  exact mul_ne_zero (mul_ne_zero (pow_ne_zero 2 nt) ne)
    ((lifted ops den).nonzero tr nd) eq

end Compact
end QSR.Integration.RankI

