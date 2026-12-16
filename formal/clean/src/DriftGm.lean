import BaseGm
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.ShearGm
open QSR.Target QSR.LocalJet Third IsLocalRing Fast PackT FaceZ ShearGc ShearGd
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 280000000
set_option maxRecDepth 170000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K}
variable {e i s t : K} {κ ι : ResidueField O}

theorem z5 (f : Origin h O e i κ ι) :
    δ^[5] (ShearGd.Z h i) = ((((((((((((((((((((((((((((((((((((((((((((((((((-((128:ℕ):K))*((A h)^3))*((Vt h i)^3))-(((((192:ℕ):K)*((A h)^2))*(q68 h))*((Vt h i)^2)))+(((((64:ℕ):K)*((A h)^2))*(δ (X h)))*((Vt h i)^2)))-((((24:ℕ):K)*((A h)^2))*((δ (Vt h i))^2)))+((((((208:ℕ):K)*((A h)^2))*(δ (Vt h i)))*(Vt h i))*(ShearGd.Z h i)))+((((((224:ℕ):K)*((A h)^2))*(δ (Vt h i)))*(Vt h i))*(X h)))-(((((32:ℕ):K)*((A h)^2))*(δ (δ (Vt h i))))*(Vt h i)))-(((((544:ℕ):K)*((A h)^2))*((Vt h i)^2))*((ShearGd.Z h i)^2)))-((((((416:ℕ):K)*((A h)^2))*((Vt h i)^2))*(ShearGd.Z h i))*(X h)))-(((((224:ℕ):K)*((A h)^2))*((Vt h i)^2))*((X h)^2)))-(((((96:ℕ):K)*(A h))*((q68 h)^2))*(Vt h i)))+((((((32:ℕ):K)*(A h))*(q68 h))*(δ (X h)))*(Vt h i)))+((((((104:ℕ):K)*(A h))*(q68 h))*(δ (Vt h i)))*(ShearGd.Z h i)))+((((((64:ℕ):K)*(A h))*(q68 h))*(δ (Vt h i)))*(X h)))-(((((16:ℕ):K)*(A h))*(q68 h))*(δ (δ (Vt h i)))))-((((((544:ℕ):K)*(A h))*(q68 h))*(Vt h i))*((ShearGd.Z h i)^2)))-(((((((208:ℕ):K)*(A h))*(q68 h))*(Vt h i))*(ShearGd.Z h i))*(X h)))-((((((64:ℕ):K)*(A h))*(q68 h))*(Vt h i))*((X h)^2)))-(((((24:ℕ):K)*(A h))*((δ (X h))^2))*(Vt h i)))-((((((24:ℕ):K)*(A h))*(δ (X h)))*(δ (Vt h i)))*(ShearGd.Z h i)))-((((((96:ℕ):K)*(A h))*(δ (X h)))*(δ (Vt h i)))*(X h)))+(((((24:ℕ):K)*(A h))*(δ (X h)))*(δ (δ (Vt h i)))))+((((((48:ℕ):K)*(A h))*(δ (X h)))*(Vt h i))*((ShearGd.Z h i)^2)))+(((((((48:ℕ):K)*(A h))*(δ (X h)))*(Vt h i))*(ShearGd.Z h i))*(X h)))+((((((96:ℕ):K)*(A h))*(δ (X h)))*(Vt h i))*((X h)^2)))+(((((16:ℕ):K)*(A h))*(δ (δ (X h))))*(δ (Vt h i))))-((((((8:ℕ):K)*(A h))*(δ (δ (X h))))*(Vt h i))*(ShearGd.Z h i)))-((((((32:ℕ):K)*(A h))*(δ (δ (X h))))*(Vt h i))*(X h)))+(((((120:ℕ):K)*(A h))*(δ (Vt h i)))*((ShearGd.Z h i)^3)))+((((((96:ℕ):K)*(A h))*(δ (Vt h i)))*((ShearGd.Z h i)^2))*(X h)))+((((((48:ℕ):K)*(A h))*(δ (Vt h i)))*(ShearGd.Z h i))*((X h)^2)))+(((((64:ℕ):K)*(A h))*(δ (Vt h i)))*((X h)^3)))+(((((4:ℕ):K)*(A h))*(δ (δ (δ (X h)))))*(Vt h i)))-(((((24:ℕ):K)*(A h))*(δ (δ (Vt h i))))*((ShearGd.Z h i)^2)))-((((((24:ℕ):K)*(A h))*(δ (δ (Vt h i))))*(ShearGd.Z h i))*(X h)))-(((((48:ℕ):K)*(A h))*(δ (δ (Vt h i))))*((X h)^2)))+(((((4:ℕ):K)*(A h))*(δ (δ (δ (Vt h i)))))*(ShearGd.Z h i)))+(((((16:ℕ):K)*(A h))*(δ (δ (δ (Vt h i)))))*(X h)))-(((((480:ℕ):K)*(A h))*(Vt h i))*((ShearGd.Z h i)^4)))-((((((240:ℕ):K)*(A h))*(Vt h i))*((ShearGd.Z h i)^3))*(X h)))-((((((96:ℕ):K)*(A h))*(Vt h i))*((ShearGd.Z h i)^2))*((X h)^2)))-((((((32:ℕ):K)*(A h))*(Vt h i))*(ShearGd.Z h i))*((X h)^3)))-(((((32:ℕ):K)*(A h))*(Vt h i))*((X h)^4)))-((((2:ℕ):K)*(A h))*(δ (δ (δ (δ (Vt h i)))))))-(((16:ℕ):K)*((q68 h)^3)))-((((136:ℕ):K)*((q68 h)^2))*((ShearGd.Z h i)^2)))-((((240:ℕ):K)*(q68 h))*((ShearGd.Z h i)^4)))-(((120:ℕ):K)*((ShearGd.Z h i)^6))) := by
  rw [show δ^[5] (ShearGd.Z h i)=δ (δ^[4] (ShearGd.Z h i)) from rfl,f.z4]
  simp only [map_add,map_sub,map_neg,Derivation.map_natCast,Derivation.leibniz,Derivation.leibniz_pow,
    smul_eq_mul,nsmul_eq_mul,Time0t.qzero,dA,f.dZ]
  ring

end QSR.Integration.Ord.AxisField.Lower.ShearGm
