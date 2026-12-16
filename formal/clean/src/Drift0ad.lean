import Final0ac
import PullGd
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.Triple0ac
open QSR.Target QSR.LocalJet Third IsLocalRing Fast PackT FaceZ ShearGc ShearGd Faint0ab
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 280000000
set_option maxRecDepth 170000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K}
variable {e i s t : K} {ν : ℚ} {ι : ResidueField O}

theorem Weak.z1 (f : Weak h O e i ν ι) :
    δ^[1] (ShearGd.Z h i) = (((((-((2:ℕ):K))*(A h))*(Vt h i))-(q68 h))-((ShearGd.Z h i)^2)) := by
  rw [show δ^[1] (ShearGd.Z h i)=δ (δ^[0] (ShearGd.Z h i)) from rfl,Function.iterate_zero_apply]
  simp only [map_add,map_sub,map_neg,Derivation.map_natCast,Derivation.leibniz,Derivation.leibniz_pow,
    smul_eq_mul,nsmul_eq_mul,Time0t.qzero,dA,f.dZ]
  ring

theorem Weak.z2 (f : Weak h O e i ν ι) :
    δ^[2] (ShearGd.Z h i) = (((((((-((2:ℕ):K))*(A h))*(δ (Vt h i)))+(((((4:ℕ):K)*(A h))*(Vt h i))*(ShearGd.Z h i)))+(((((4:ℕ):K)*(A h))*(Vt h i))*(X h)))+((((2:ℕ):K)*(q68 h))*(ShearGd.Z h i)))+(((2:ℕ):K)*((ShearGd.Z h i)^3))) := by
  rw [show δ^[2] (ShearGd.Z h i)=δ (δ^[1] (ShearGd.Z h i)) from rfl,f.z1]
  simp only [map_add,map_sub,map_neg,Derivation.map_natCast,Derivation.leibniz,Derivation.leibniz_pow,
    smul_eq_mul,nsmul_eq_mul,Time0t.qzero,dA,f.dZ]
  ring

theorem Weak.z3 (f : Weak h O e i ν ι) :
    δ^[3] (ShearGd.Z h i) = ((((((((((((((-((8:ℕ):K))*((A h)^2))*((Vt h i)^2))-(((((8:ℕ):K)*(A h))*(q68 h))*(Vt h i)))+(((((4:ℕ):K)*(A h))*(δ (X h)))*(Vt h i)))+(((((4:ℕ):K)*(A h))*(δ (Vt h i)))*(ShearGd.Z h i)))+(((((8:ℕ):K)*(A h))*(δ (Vt h i)))*(X h)))-((((2:ℕ):K)*(A h))*(δ (δ (Vt h i)))))-(((((16:ℕ):K)*(A h))*(Vt h i))*((ShearGd.Z h i)^2)))-((((((8:ℕ):K)*(A h))*(Vt h i))*(ShearGd.Z h i))*(X h)))-(((((8:ℕ):K)*(A h))*(Vt h i))*((X h)^2)))-(((2:ℕ):K)*((q68 h)^2)))-((((8:ℕ):K)*(q68 h))*((ShearGd.Z h i)^2)))-(((6:ℕ):K)*((ShearGd.Z h i)^4))) := by
  rw [show δ^[3] (ShearGd.Z h i)=δ (δ^[2] (ShearGd.Z h i)) from rfl,f.z2]
  simp only [map_add,map_sub,map_neg,Derivation.map_natCast,Derivation.leibniz,Derivation.leibniz_pow,
    smul_eq_mul,nsmul_eq_mul,Time0t.qzero,dA,f.dZ]
  ring

theorem Weak.z4 (f : Weak h O e i ν ι) :
    δ^[4] (ShearGd.Z h i) = ((((((((((((((((((((((((((-((24:ℕ):K))*((A h)^2))*(δ (Vt h i)))*(Vt h i))+(((((64:ℕ):K)*((A h)^2))*((Vt h i)^2))*(ShearGd.Z h i)))+(((((48:ℕ):K)*((A h)^2))*((Vt h i)^2))*(X h)))-(((((12:ℕ):K)*(A h))*(q68 h))*(δ (Vt h i))))+((((((64:ℕ):K)*(A h))*(q68 h))*(Vt h i))*(ShearGd.Z h i)))+((((((24:ℕ):K)*(A h))*(q68 h))*(Vt h i))*(X h)))+(((((12:ℕ):K)*(A h))*(δ (X h)))*(δ (Vt h i))))-((((((8:ℕ):K)*(A h))*(δ (X h)))*(Vt h i))*(ShearGd.Z h i)))-((((((24:ℕ):K)*(A h))*(δ (X h)))*(Vt h i))*(X h)))+(((((4:ℕ):K)*(A h))*(δ (δ (X h))))*(Vt h i)))-(((((20:ℕ):K)*(A h))*(δ (Vt h i)))*((ShearGd.Z h i)^2)))-((((((16:ℕ):K)*(A h))*(δ (Vt h i)))*(ShearGd.Z h i))*(X h)))-(((((24:ℕ):K)*(A h))*(δ (Vt h i)))*((X h)^2)))+(((((4:ℕ):K)*(A h))*(δ (δ (Vt h i))))*(ShearGd.Z h i)))+(((((12:ℕ):K)*(A h))*(δ (δ (Vt h i))))*(X h)))-((((2:ℕ):K)*(A h))*(δ (δ (δ (Vt h i))))))+(((((80:ℕ):K)*(A h))*(Vt h i))*((ShearGd.Z h i)^3)))+((((((40:ℕ):K)*(A h))*(Vt h i))*((ShearGd.Z h i)^2))*(X h)))+((((((16:ℕ):K)*(A h))*(Vt h i))*(ShearGd.Z h i))*((X h)^2)))+(((((16:ℕ):K)*(A h))*(Vt h i))*((X h)^3)))+((((16:ℕ):K)*((q68 h)^2))*(ShearGd.Z h i)))+((((40:ℕ):K)*(q68 h))*((ShearGd.Z h i)^3)))+(((24:ℕ):K)*((ShearGd.Z h i)^5))) := by
  rw [show δ^[4] (ShearGd.Z h i)=δ (δ^[3] (ShearGd.Z h i)) from rfl,f.z3]
  simp only [map_add,map_sub,map_neg,Derivation.map_natCast,Derivation.leibniz,Derivation.leibniz_pow,
    smul_eq_mul,nsmul_eq_mul,Time0t.qzero,dA,f.dZ]
  ring


end QSR.Integration.Ord.AxisField.Lower.Triple0ac
