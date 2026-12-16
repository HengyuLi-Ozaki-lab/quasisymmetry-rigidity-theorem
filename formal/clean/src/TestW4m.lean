import WeightW4m
import RawW4m
import DataGW4m
import DataHW4m
import DataJW4m
import DataJumpW4m
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack Transport4c
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 1600000000
set_option maxRecDepth 230000
namespace Face4m
open Drift4d Spectrum4j
open Face4h (b e used chart cube useForm check3 candidate shift mdq mdj alpha beta m0 m1 m2 lowQ lowJ chartE)
theorem gradeerrX : enough outside 3 2 errX=true := by decide +kernel
theorem gradeerrZ : enough outside 3 2 errZ=true := by decide +kernel
theorem gradeerrP : enough outside 3 2 errP=true := by decide +kernel
theorem gradeerrE : enough outside 3 2 errE=true := by decide +kernel
theorem gradeerrA : enough outside 3 2 errA=true := by decide +kernel
theorem gradeerrD : enough outside 3 2 errD=true := by decide +kernel
theorem gradeerrW : enough outside 3 2 errW=true := by decide +kernel
theorem gradeerrF : enough outside 3 2 errF=true := by decide +kernel
theorem gradecutG : enough localTag 3 2 cutG=true := by decide +kernel
theorem gradecutH : enough localTag 3 2 cutH=true := by decide +kernel
theorem gradecutJ : enough localTag 3 2 cutJ=true := by decide +kernel
theorem gradecutJump : enough localTag 3 2 cutJump=true := by decide +kernel
theorem gradelifted : enough localTag 2 2 lifted=true := by decide +kernel

end Face4m
end QSR.Integration.Ord.AxisField.Lower
