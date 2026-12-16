import Slice0U
import Slice1U
import Slice2U
import Slice3U
import Slice4U
import Slice5U
import Slice6U
import Slice7U
import Slice8U
import Slice9U
import Slice10U
import Slice11U
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.PackT.U2
set_option maxHeartbeats 1800000000
set_option maxRecDepth 260000

noncomputable def sourceF := (cat (cat (cat old0 (cat old1 old2)) (cat old3 (cat old4 old5))) (cat (cat old6 (cat old7 old8)) (cat old9 (cat old10 old11))))
noncomputable def destF := (Data.plus (Data.plus (Data.plus new0 (Data.plus new1 new2)) (Data.plus new3 (Data.plus new4 new5))) (Data.plus (Data.plus new6 (Data.plus new7 new8)) (Data.plus new9 (Data.plus new10 new11))))

theorem source_eq : sourceF = f2s.p := by
  apply matchesRawU_spec
  decide +kernel

theorem dest_eq : destF = rowF := by
  apply matchesU_spec
  decide +kernel

theorem fullF : Part f2s.p rowF := by
  rw [←source_eq,←dest_eq]
  intro O ν
  exact (Part.join (Part.join (Part.join slice0 (Part.join slice1 slice2)) (Part.join slice3 (Part.join slice4 slice5))) (Part.join (Part.join slice6 (Part.join slice7 slice8)) (Part.join slice9 (Part.join slice10 slice11))))

end QSR.Integration.Ord.AxisField.Lower.PackT.U2
