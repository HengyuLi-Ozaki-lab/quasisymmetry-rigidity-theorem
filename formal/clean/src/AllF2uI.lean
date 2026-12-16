import Slice0UI
import Slice1UI
import Slice2UI
import Slice3UI
import Slice4UI
import Slice5UI
import Slice6UI
import Slice7UI
import Slice8UI
import Slice9UI
import Slice10UI
import Slice11UI
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.PackT.U2.GenI
set_option maxHeartbeats 4100000000
set_option maxRecDepth 260000

noncomputable def sourceF := (cat (cat (cat old0 (cat old1 old2)) (cat old3 (cat old4 old5))) (cat (cat old6 (cat old7 old8)) (cat old9 (cat old10 old11))))
noncomputable def destF := (Data.plus (Data.plus (Data.plus new0 (Data.plus new1 new2)) (Data.plus new3 (Data.plus new4 new5))) (Data.plus (Data.plus new6 (Data.plus new7 new8)) (Data.plus new9 (Data.plus new10 new11))))

theorem source_eq : sourceF = f2s.p := by
  apply matchesRawU_spec
  decide +kernel

theorem dest_eq : destF = rowFAI := by
  apply matchesU_spec
  decide +kernel

theorem fullFAI : PartAI f2s.p rowFAI := by
  rw [←source_eq,←dest_eq]
  intro O ν
  exact (PartAI.join (PartAI.join (PartAI.join slice0 (PartAI.join slice1 slice2)) (PartAI.join slice3 (PartAI.join slice4 slice5))) (PartAI.join (PartAI.join slice6 (PartAI.join slice7 slice8)) (PartAI.join slice9 (PartAI.join slice10 slice11))))

end QSR.Integration.Ord.AxisField.Lower.PackT.U2.GenI
