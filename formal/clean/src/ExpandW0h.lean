import TermsW0h
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 130000000
set_option maxRecDepth 74000

theorem expand0h {F : Type} [CommRing F] (x m L H d u e b c : F) :
    raw0h x m L H d u e b c =
    cf0W0h m L H d u e b c + x*(
    cf1W0h m L H d u e b c + x*(
    cf2W0h m L H d u e b c + x*(
    cf3W0h m L H d u e b c + x*(
    cf4W0h m L H d u e b c + x*(
    cf5W0h m L H d u e b c + x*(
    cf6W0h m L H d u e b c + x*(
    cf7W0h m L H d u e b c + x*(
    cf8W0h m L H d u e b c + x*(
    cf9W0h m L H d u e b c + x*(
    cf10W0h m L H d u e b c + x*(
    cf11W0h m L H d u e b c + x*(
    cf12W0h m L H d u e b c)))))))))))) := by
  unfold raw0h cf0W0h cf1W0h cf2W0h cf3W0h cf4W0h cf5W0h cf6W0h cf7W0h cf8W0h cf9W0h cf10W0h cf11W0h cf12W0h
  ring

end QSR.Integration.Ord.AxisField.Lower
