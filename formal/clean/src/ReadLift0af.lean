import CutLift0af
import Rates0af
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.Small0af
open QSR.Target QSR.LocalJet Third IsLocalRing Fast PackT FaceZ Triple0ac ShearGd
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 240000000
set_option maxRecDepth 180000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K}
variable {s t z e i : K} {ν : ℚ} {ι : ResidueField O}
theorem rowLift_unfold (h : Ready u m) (r : Remaining) (i : K) :
    rowLift h r i=0+i*((((((((((((((((-32)*(realInclusion m.a))*(δ (X h)))*(δ (Vt h i)))*((k h)^8))-(((((40*(realInclusion m.a))*(δ (X h)))*((k h)^8))*(Vt h i))*(ShearGd.Z h i)))+(((((32*(realInclusion m.a))*(δ (X h)))*((k h)^8))*(Vt h i))*(X h)))-((((16*(realInclusion m.a))*(δ (δ (X h))))*((k h)^8))*(Vt h i)))+((((8*(realInclusion m.a))*(δ (Vt h i)))*((k h)^8))*((ShearGd.Z h i)^2)))-(((((72*(realInclusion m.a))*(δ (Vt h i)))*((k h)^8))*(ShearGd.Z h i))*(X h)))+((((32*(realInclusion m.a))*(δ (Vt h i)))*((k h)^8))*((X h)^2)))+((((16*(realInclusion m.a))*(δ (δ (Vt h i))))*((k h)^8))*(ShearGd.Z h i)))-((((16*(realInclusion m.a))*(δ (δ (Vt h i))))*((k h)^8))*(X h)))-((((24*(realInclusion m.a))*((k h)^8))*(Vt h i))*((ShearGd.Z h i)^3)))+(((((64*(realInclusion m.a))*((k h)^8))*(Vt h i))*((ShearGd.Z h i)^2))*(X h)))-(((((16*(realInclusion m.a))*((k h)^8))*(Vt h i))*(ShearGd.Z h i))*((X h)^2))) := by
  have z : rowLift h r i = ((0:ℕ):K)+i*((((((((((((((((-((32:ℕ):K))*(realInclusion m.a))*(δ (X h)))*(δ (Vt h i)))*((k h)^8))-(((((((40:ℕ):K)*(realInclusion m.a))*(δ (X h)))*((k h)^8))*(Vt h i))*(ShearGd.Z h i)))+(((((((32:ℕ):K)*(realInclusion m.a))*(δ (X h)))*((k h)^8))*(Vt h i))*(X h)))-((((((16:ℕ):K)*(realInclusion m.a))*(δ (δ (X h))))*((k h)^8))*(Vt h i)))+((((((8:ℕ):K)*(realInclusion m.a))*(δ (Vt h i)))*((k h)^8))*((ShearGd.Z h i)^2)))-(((((((72:ℕ):K)*(realInclusion m.a))*(δ (Vt h i)))*((k h)^8))*(ShearGd.Z h i))*(X h)))+((((((32:ℕ):K)*(realInclusion m.a))*(δ (Vt h i)))*((k h)^8))*((X h)^2)))+((((((16:ℕ):K)*(realInclusion m.a))*(δ (δ (Vt h i))))*((k h)^8))*(ShearGd.Z h i)))-((((((16:ℕ):K)*(realInclusion m.a))*(δ (δ (Vt h i))))*((k h)^8))*(X h)))-((((((24:ℕ):K)*(realInclusion m.a))*((k h)^8))*(Vt h i))*((ShearGd.Z h i)^3)))+(((((((64:ℕ):K)*(realInclusion m.a))*((k h)^8))*(Vt h i))*((ShearGd.Z h i)^2))*(X h)))-(((((((16:ℕ):K)*(realInclusion m.a))*((k h)^8))*(Vt h i))*(ShearGd.Z h i))*((X h)^2))) := rfl
  simpa only [Nat.cast_zero,Nat.cast_ofNat] using z

theorem rowLift_resize {F : Type} [Field F] (e i u0 u2 u41 u42 u43 u44 u52 u53 u54 : F) (ne : e≠0) (nk : u0≠0) (nv : u52≠0) :
    (e*u0⁻¹^2)^4*(e*u52)⁻¹*(0+i*((((((((((((((((-32)*u2)*u43)*u53)*(u0^8))-(((((40*u2)*u43)*(u0^8))*u52)*u41))+(((((32*u2)*u43)*(u0^8))*u52)*u42))-((((16*u2)*u44)*(u0^8))*u52))+((((8*u2)*u53)*(u0^8))*(u41^2)))-(((((72*u2)*u53)*(u0^8))*u41)*u42))+((((32*u2)*u53)*(u0^8))*(u42^2)))+((((16*u2)*u54)*(u0^8))*u41))-((((16*u2)*u54)*(u0^8))*u42))-((((24*u2)*(u0^8))*u52)*(u41^3)))+(((((64*u2)*(u0^8))*u52)*(u41^2))*u42))-(((((16*u2)*(u0^8))*u52)*u41)*(u42^2))))=0+i*((((((((((((((((-32)*u2)*(e*e^1*u43))*(u52⁻¹*e^1*u53))*(1^8))-(((((40*u2)*(e*e^1*u43))*(1^8))*(u52⁻¹*e^0*u52))*(e*u41)))+(((((32*u2)*(e*e^1*u43))*(1^8))*(u52⁻¹*e^0*u52))*(e*e^0*u42)))-((((16*u2)*(e*e^2*u44))*(1^8))*(u52⁻¹*e^0*u52)))+((((8*u2)*(u52⁻¹*e^1*u53))*(1^8))*((e*u41)^2)))-(((((72*u2)*(u52⁻¹*e^1*u53))*(1^8))*(e*u41))*(e*e^0*u42)))+((((32*u2)*(u52⁻¹*e^1*u53))*(1^8))*((e*e^0*u42)^2)))+((((16*u2)*(u52⁻¹*e^2*u54))*(1^8))*(e*u41)))-((((16*u2)*(u52⁻¹*e^2*u54))*(1^8))*(e*e^0*u42)))-((((24*u2)*(1^8))*(u52⁻¹*e^0*u52))*((e*u41)^3)))+(((((64*u2)*(1^8))*(u52⁻¹*e^0*u52))*((e*u41)^2))*(e*e^0*u42)))-(((((16*u2)*(1^8))*(u52⁻¹*e^0*u52))*(e*u41))*((e*e^0*u42)^2))) := by
  field_simp [ne,nk]
  ring

theorem readLift (r : Remaining) (f : Weak h O e i ν ι)
    {d : ResidueField O} (nv : Vt h i≠0)
    (xt : ReadAt h O e (Vt h i)⁻¹ (Vt h i) d 1)
    (hr : Reduces O ((e*(k h)⁻¹^2)^4*(e*Vt h i)⁻¹*rowLift h r i) 0) :
    16*(putConstant f.co (m.a:ℂ))*ι*(ν:ResidueField O)*(d+1)*(d+2*ν+2)=0 := by
  letI : CharZero (ResidueField O) := f.co.characteristic
  have nk : k h ≠ 0 := inc_ne (curvature_nonzero h)
  rw [rowLift_unfold,rowLift_resize e i (k h) (realInclusion m.a) (ShearGd.Z h i) (X h) (δ (X h)) (δ (δ (X h))) (Vt h i) (δ (Vt h i)) (δ (δ (Vt h i))) f.ne nk nv] at hr
  have xx := simple f.toPlace (xmem h) f.hx
  have h0 := Reduces.one O
  have h2 := f.co.specialize (m.a:ℂ)
  have h41 := f.zz
  have h42 := (go xx f.toPlace 0).value
  have h43 := (go xx f.toPlace 1).value
  have h44 := (go xx f.toPlace 2).value
  have h52 := (go xt f.toPlace 0).value
  have h53 := (go xt f.toPlace 1).value
  have h54 := (go xt f.toPlace 2).value
  have n0 := Reduces.zero O
  have n8 : Reduces O 8 8 := by simpa only [map_ofNat] using f.co.specialize (8:ℂ)
  have n16 : Reduces O 16 16 := by simpa only [map_ofNat] using f.co.specialize (16:ℂ)
  have n24 : Reduces O 24 24 := by simpa only [map_ofNat] using f.co.specialize (24:ℂ)
  have n32 : Reduces O 32 32 := by simpa only [map_ofNat] using f.co.specialize (32:ℂ)
  have n40 : Reduces O 40 40 := by simpa only [map_ofNat] using f.co.specialize (40:ℂ)
  have n64 : Reduces O 64 64 := by simpa only [map_ofNat] using f.co.specialize (64:ℂ)
  have n72 : Reduces O 72 72 := by simpa only [map_ofNat] using f.co.specialize (72:ℂ)
  have v0 := n0.add (f.ri.mul ((((((((((((((((n32.neg).mul h2).mul h43).mul h53).mul (h0.pow 8)).sub (((((n40.mul h2).mul h43).mul (h0.pow 8)).mul h52).mul h41)).add (((((n32.mul h2).mul h43).mul (h0.pow 8)).mul h52).mul h42)).sub ((((n16.mul h2).mul h44).mul (h0.pow 8)).mul h52)).add ((((n8.mul h2).mul h53).mul (h0.pow 8)).mul (h41.pow 2))).sub (((((n72.mul h2).mul h53).mul (h0.pow 8)).mul h41).mul h42)).add ((((n32.mul h2).mul h53).mul (h0.pow 8)).mul (h42.pow 2))).add ((((n16.mul h2).mul h54).mul (h0.pow 8)).mul h41)).sub ((((n16.mul h2).mul h54).mul (h0.pow 8)).mul h42)).sub ((((n24.mul h2).mul (h0.pow 8)).mul h52).mul (h41.pow 3))).add (((((n64.mul h2).mul (h0.pow 8)).mul h52).mul (h41.pow 2)).mul h42)).sub (((((n16.mul h2).mul (h0.pow 8)).mul h52).mul h41).mul (h42.pow 2))))
  have hit := v0.unique hr
  simp only [show ∀ d : ResidueField O, rf d 0 = 1 from fun _ => rfl,r1,r2,r3,r4,Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one] at hit
  linear_combination hit


end QSR.Integration.Ord.AxisField.Lower.Small0af
