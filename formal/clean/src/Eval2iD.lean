import Data2iD
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
set_option maxHeartbeats 360000000
set_option maxRecDepth 200000
variable {F : Type} [Field F] [CharZero F] (p t m e : F)

theorem eval0_2iD : G0_2i p t m (e-m/2) = 2*obs2h p t m e := by
  unfold G0_2i obs2h
  push_cast
  ring

theorem eval1_2iD : G1_2i p t m (e-m/2) = 2*first2h p t m e := by
  unfold G1_2i first2h
  push_cast
  ring

theorem eval2_2iD : G2_2i p t m (e-m/2) = 2*second2h p t m e := by
  unfold G2_2i second2h
  push_cast
  ring

end QSR.Integration.Ord.AxisField.Lower
