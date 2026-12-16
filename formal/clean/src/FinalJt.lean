import Reduce3Jt
import Reduce4Jt
import Reduce5Jt
import Univariate4Jt
import Univariate5Jt
import GcdJt

noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.TenJet
open QSR.Target QSR.LocalJet Third IsLocalRing Fast PackT
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 900000000
set_option maxRecDepth 200000
attribute [local instance] czW1f


theorem noCommon (B C t : ℂ)
    (h2 : f2.read (env B C t 1)=0) (h3 : f3.read (env B C t 1)=0)
    (h4 : f4.read (env B C t 1)=0) (h5 : f5.read (env B C t 1)=0) : False := by
  have a := equal B C t h3 h2 relation3
  have b := equal B C t h4 h2 relation4
  have c := equal B C t h5 h2 relation5
  have s := eliminate (C-2*B) C t (u:=scale4) (by decide +kernel) a b sylvester4
  have u := eliminate (C-2*B) C t (u:=scale5) (by decide +kernel) a c sylvester5
  exact endgame (C-2*B) C t (u:=divisor) (by decide +kernel) s u bezout

end QSR.Integration.Ord.AxisField.Lower.TenJet
