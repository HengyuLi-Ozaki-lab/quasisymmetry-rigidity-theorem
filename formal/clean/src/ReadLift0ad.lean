import CutLift0ad
import Rates0ad
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.Triple0ac
open QSR.Target QSR.LocalJet Third IsLocalRing Fast PackT FaceZ ShearGd Faint0ab
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 280000000
set_option maxRecDepth 170000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K}
variable {e i s t : K} {ν : ℚ} {ι : ResidueField O}

theorem rowLift_unfold (h : Ready u m) (r : Remaining) (i : K) :
    rowLift h r i=((((((((((((((((((((((((96*((realInclusion m.a)^2))*((δ (X h))^2))*((k h)^10))*(Vt h i))+(((((96*((realInclusion m.a)^2))*(δ (X h)))*(δ (Vt h i)))*((k h)^10))*(ShearGd.Z h i)))-(((((96*((realInclusion m.a)^2))*(δ (X h)))*(δ (Vt h i)))*((k h)^10))*(X h)))-((((48*((realInclusion m.a)^2))*(δ (X h)))*(δ (δ (Vt h i))))*((k h)^10)))+(((((792*((realInclusion m.a)^2))*(δ (X h)))*((k h)^10))*(Vt h i))*((ShearGd.Z h i)^2)))-((((((480*((realInclusion m.a)^2))*(δ (X h)))*((k h)^10))*(Vt h i))*(ShearGd.Z h i))*(X h)))+((((48*((realInclusion m.a)^2))*(δ (δ (X h))))*(δ (Vt h i)))*((k h)^10)))-(((((216*((realInclusion m.a)^2))*(δ (δ (X h))))*((k h)^10))*(Vt h i))*(ShearGd.Z h i)))+(((((96*((realInclusion m.a)^2))*(δ (δ (X h))))*((k h)^10))*(Vt h i))*(X h)))-((((24*((realInclusion m.a)^2))*(δ (Vt h i)))*((k h)^10))*((ShearGd.Z h i)^3)))+(((((72*((realInclusion m.a)^2))*(δ (Vt h i)))*((k h)^10))*((ShearGd.Z h i)^2))*(X h)))-(((((144*((realInclusion m.a)^2))*(δ (Vt h i)))*((k h)^10))*(ShearGd.Z h i))*((X h)^2)))+((((48*((realInclusion m.a)^2))*(δ (δ (δ (X h)))))*((k h)^10))*(Vt h i)))-((((264*((realInclusion m.a)^2))*(δ (δ (Vt h i))))*((k h)^10))*((ShearGd.Z h i)^2)))+(((((312*((realInclusion m.a)^2))*(δ (δ (Vt h i))))*((k h)^10))*(ShearGd.Z h i))*(X h)))-((((96*((realInclusion m.a)^2))*(δ (δ (Vt h i))))*((k h)^10))*((X h)^2)))+((((48*((realInclusion m.a)^2))*((k h)^10))*(δ (δ (δ (Vt h i)))))*(ShearGd.Z h i)))-((((48*((realInclusion m.a)^2))*((k h)^10))*(δ (δ (δ (Vt h i)))))*(X h)))+((((1656*((realInclusion m.a)^2))*((k h)^10))*(Vt h i))*((ShearGd.Z h i)^4)))-(((((1152*((realInclusion m.a)^2))*((k h)^10))*(Vt h i))*((ShearGd.Z h i)^3))*(X h)))+(((((240*((realInclusion m.a)^2))*((k h)^10))*(Vt h i))*((ShearGd.Z h i)^2))*((X h)^2)))+i*0 := by
  have z : rowLift h r i = ((((((((((((((((((((((((((96:ℕ):K)*((realInclusion m.a)^2))*((δ (X h))^2))*((k h)^10))*(Vt h i))+(((((((96:ℕ):K)*((realInclusion m.a)^2))*(δ (X h)))*(δ (Vt h i)))*((k h)^10))*(ShearGd.Z h i)))-(((((((96:ℕ):K)*((realInclusion m.a)^2))*(δ (X h)))*(δ (Vt h i)))*((k h)^10))*(X h)))-((((((48:ℕ):K)*((realInclusion m.a)^2))*(δ (X h)))*(δ (δ (Vt h i))))*((k h)^10)))+(((((((792:ℕ):K)*((realInclusion m.a)^2))*(δ (X h)))*((k h)^10))*(Vt h i))*((ShearGd.Z h i)^2)))-((((((((480:ℕ):K)*((realInclusion m.a)^2))*(δ (X h)))*((k h)^10))*(Vt h i))*(ShearGd.Z h i))*(X h)))+((((((48:ℕ):K)*((realInclusion m.a)^2))*(δ (δ (X h))))*(δ (Vt h i)))*((k h)^10)))-(((((((216:ℕ):K)*((realInclusion m.a)^2))*(δ (δ (X h))))*((k h)^10))*(Vt h i))*(ShearGd.Z h i)))+(((((((96:ℕ):K)*((realInclusion m.a)^2))*(δ (δ (X h))))*((k h)^10))*(Vt h i))*(X h)))-((((((24:ℕ):K)*((realInclusion m.a)^2))*(δ (Vt h i)))*((k h)^10))*((ShearGd.Z h i)^3)))+(((((((72:ℕ):K)*((realInclusion m.a)^2))*(δ (Vt h i)))*((k h)^10))*((ShearGd.Z h i)^2))*(X h)))-(((((((144:ℕ):K)*((realInclusion m.a)^2))*(δ (Vt h i)))*((k h)^10))*(ShearGd.Z h i))*((X h)^2)))+((((((48:ℕ):K)*((realInclusion m.a)^2))*(δ (δ (δ (X h)))))*((k h)^10))*(Vt h i)))-((((((264:ℕ):K)*((realInclusion m.a)^2))*(δ (δ (Vt h i))))*((k h)^10))*((ShearGd.Z h i)^2)))+(((((((312:ℕ):K)*((realInclusion m.a)^2))*(δ (δ (Vt h i))))*((k h)^10))*(ShearGd.Z h i))*(X h)))-((((((96:ℕ):K)*((realInclusion m.a)^2))*(δ (δ (Vt h i))))*((k h)^10))*((X h)^2)))+((((((48:ℕ):K)*((realInclusion m.a)^2))*((k h)^10))*(δ (δ (δ (Vt h i)))))*(ShearGd.Z h i)))-((((((48:ℕ):K)*((realInclusion m.a)^2))*((k h)^10))*(δ (δ (δ (Vt h i)))))*(X h)))+((((((1656:ℕ):K)*((realInclusion m.a)^2))*((k h)^10))*(Vt h i))*((ShearGd.Z h i)^4)))-(((((((1152:ℕ):K)*((realInclusion m.a)^2))*((k h)^10))*(Vt h i))*((ShearGd.Z h i)^3))*(X h)))+(((((((240:ℕ):K)*((realInclusion m.a)^2))*((k h)^10))*(Vt h i))*((ShearGd.Z h i)^2))*((X h)^2)))+i*((0:ℕ):K) := rfl
  simpa only [Nat.cast_zero,Nat.cast_ofNat] using z

theorem rowLift_resize {F : Type} [Field F] (e i u0 u2 u41 u42 u43 u44 u45 u52 u53 u54 u55 : F) (ne : e≠0) (nk : u0≠0) (nv : u52≠0) :
    (e*u0⁻¹^2)^5*(e*u52)⁻¹*(((((((((((((((((((((((((96*(u2^2))*(u43^2))*(u0^10))*u52)+(((((96*(u2^2))*u43)*u53)*(u0^10))*u41))-(((((96*(u2^2))*u43)*u53)*(u0^10))*u42))-((((48*(u2^2))*u43)*u54)*(u0^10)))+(((((792*(u2^2))*u43)*(u0^10))*u52)*(u41^2)))-((((((480*(u2^2))*u43)*(u0^10))*u52)*u41)*u42))+((((48*(u2^2))*u44)*u53)*(u0^10)))-(((((216*(u2^2))*u44)*(u0^10))*u52)*u41))+(((((96*(u2^2))*u44)*(u0^10))*u52)*u42))-((((24*(u2^2))*u53)*(u0^10))*(u41^3)))+(((((72*(u2^2))*u53)*(u0^10))*(u41^2))*u42))-(((((144*(u2^2))*u53)*(u0^10))*u41)*(u42^2)))+((((48*(u2^2))*u45)*(u0^10))*u52))-((((264*(u2^2))*u54)*(u0^10))*(u41^2)))+(((((312*(u2^2))*u54)*(u0^10))*u41)*u42))-((((96*(u2^2))*u54)*(u0^10))*(u42^2)))+((((48*(u2^2))*(u0^10))*u55)*u41))-((((48*(u2^2))*(u0^10))*u55)*u42))+((((1656*(u2^2))*(u0^10))*u52)*(u41^4)))-(((((1152*(u2^2))*(u0^10))*u52)*(u41^3))*u42))+(((((240*(u2^2))*(u0^10))*u52)*(u41^2))*(u42^2)))+i*0)=((((((((((((((((((((((((96*(u2^2))*((e*e^1*u43)^2))*(1^10))*(u52⁻¹*e^0*u52))+(((((96*(u2^2))*(e*e^1*u43))*(u52⁻¹*e^1*u53))*(1^10))*(e*u41)))-(((((96*(u2^2))*(e*e^1*u43))*(u52⁻¹*e^1*u53))*(1^10))*(e*e^0*u42)))-((((48*(u2^2))*(e*e^1*u43))*(u52⁻¹*e^2*u54))*(1^10)))+(((((792*(u2^2))*(e*e^1*u43))*(1^10))*(u52⁻¹*e^0*u52))*((e*u41)^2)))-((((((480*(u2^2))*(e*e^1*u43))*(1^10))*(u52⁻¹*e^0*u52))*(e*u41))*(e*e^0*u42)))+((((48*(u2^2))*(e*e^2*u44))*(u52⁻¹*e^1*u53))*(1^10)))-(((((216*(u2^2))*(e*e^2*u44))*(1^10))*(u52⁻¹*e^0*u52))*(e*u41)))+(((((96*(u2^2))*(e*e^2*u44))*(1^10))*(u52⁻¹*e^0*u52))*(e*e^0*u42)))-((((24*(u2^2))*(u52⁻¹*e^1*u53))*(1^10))*((e*u41)^3)))+(((((72*(u2^2))*(u52⁻¹*e^1*u53))*(1^10))*((e*u41)^2))*(e*e^0*u42)))-(((((144*(u2^2))*(u52⁻¹*e^1*u53))*(1^10))*(e*u41))*((e*e^0*u42)^2)))+((((48*(u2^2))*(e*e^3*u45))*(1^10))*(u52⁻¹*e^0*u52)))-((((264*(u2^2))*(u52⁻¹*e^2*u54))*(1^10))*((e*u41)^2)))+(((((312*(u2^2))*(u52⁻¹*e^2*u54))*(1^10))*(e*u41))*(e*e^0*u42)))-((((96*(u2^2))*(u52⁻¹*e^2*u54))*(1^10))*((e*e^0*u42)^2)))+((((48*(u2^2))*(1^10))*(u52⁻¹*e^3*u55))*(e*u41)))-((((48*(u2^2))*(1^10))*(u52⁻¹*e^3*u55))*(e*e^0*u42)))+((((1656*(u2^2))*(1^10))*(u52⁻¹*e^0*u52))*((e*u41)^4)))-(((((1152*(u2^2))*(1^10))*(u52⁻¹*e^0*u52))*((e*u41)^3))*(e*e^0*u42)))+(((((240*(u2^2))*(1^10))*(u52⁻¹*e^0*u52))*((e*u41)^2))*((e*e^0*u42)^2)))+i*0 := by
  field_simp [ne,nk]
  ring

theorem readLift (r : Remaining) (f : Weak h O e i ν ι)
    {d : ResidueField O} (nv : Vt h i≠0)
    (xt : ReadAt h O e (Vt h i)⁻¹ (Vt h i) d 1)
    (hr : Reduces O ((e*(k h)⁻¹^2)^5*(e*Vt h i)⁻¹*rowLift h r i) 0) :
    24*(putConstant f.co (m.a:ℂ))^2*((ν:ResidueField O)-1)*
      (2*d^3-4*d^2*ν+17*d^2-2*d*ν+14*d+42*ν-69)=0 := by
  letI : CharZero (ResidueField O) := f.co.characteristic
  have nk : k h ≠ 0 := inc_ne (curvature_nonzero h)
  rw [rowLift_unfold,rowLift_resize e i (k h) (realInclusion m.a) (ShearGd.Z h i) (X h) (δ (X h)) (δ (δ (X h))) (δ (δ (δ (X h)))) (Vt h i) (δ (Vt h i)) (δ (δ (Vt h i))) (δ (δ (δ (Vt h i)))) f.ne nk nv] at hr
  have xx := simple f.toPlace (xmem h) f.hx
  have h0 := Reduces.one O
  have h2 := f.co.specialize (m.a:ℂ)
  have h41 := f.zz
  have h42 := (xx.run f.toPlace 0).value
  have h43 := (xx.run f.toPlace 1).value
  have h44 := (xx.run f.toPlace 2).value
  have h45 := (xx.run f.toPlace 3).value
  have h52 := (xt.run f.toPlace 0).value
  have h53 := (xt.run f.toPlace 1).value
  have h54 := (xt.run f.toPlace 2).value
  have h55 := (xt.run f.toPlace 3).value
  have n0 := Reduces.zero O
  have n24 : Reduces O 24 24 := by simpa only [map_ofNat] using f.co.specialize (24:ℂ)
  have n48 : Reduces O 48 48 := by simpa only [map_ofNat] using f.co.specialize (48:ℂ)
  have n72 : Reduces O 72 72 := by simpa only [map_ofNat] using f.co.specialize (72:ℂ)
  have n96 : Reduces O 96 96 := by simpa only [map_ofNat] using f.co.specialize (96:ℂ)
  have n144 : Reduces O 144 144 := by simpa only [map_ofNat] using f.co.specialize (144:ℂ)
  have n216 : Reduces O 216 216 := by simpa only [map_ofNat] using f.co.specialize (216:ℂ)
  have n240 : Reduces O 240 240 := by simpa only [map_ofNat] using f.co.specialize (240:ℂ)
  have n264 : Reduces O 264 264 := by simpa only [map_ofNat] using f.co.specialize (264:ℂ)
  have n312 : Reduces O 312 312 := by simpa only [map_ofNat] using f.co.specialize (312:ℂ)
  have n480 : Reduces O 480 480 := by simpa only [map_ofNat] using f.co.specialize (480:ℂ)
  have n792 : Reduces O 792 792 := by simpa only [map_ofNat] using f.co.specialize (792:ℂ)
  have n1152 : Reduces O 1152 1152 := by simpa only [map_ofNat] using f.co.specialize (1152:ℂ)
  have n1656 : Reduces O 1656 1656 := by simpa only [map_ofNat] using f.co.specialize (1656:ℂ)
  have v0 := ((((((((((((((((((((((((n96.mul (h2.pow 2)).mul (h43.pow 2)).mul (h0.pow 10)).mul h52).add (((((n96.mul (h2.pow 2)).mul h43).mul h53).mul (h0.pow 10)).mul h41)).sub (((((n96.mul (h2.pow 2)).mul h43).mul h53).mul (h0.pow 10)).mul h42)).sub ((((n48.mul (h2.pow 2)).mul h43).mul h54).mul (h0.pow 10))).add (((((n792.mul (h2.pow 2)).mul h43).mul (h0.pow 10)).mul h52).mul (h41.pow 2))).sub ((((((n480.mul (h2.pow 2)).mul h43).mul (h0.pow 10)).mul h52).mul h41).mul h42)).add ((((n48.mul (h2.pow 2)).mul h44).mul h53).mul (h0.pow 10))).sub (((((n216.mul (h2.pow 2)).mul h44).mul (h0.pow 10)).mul h52).mul h41)).add (((((n96.mul (h2.pow 2)).mul h44).mul (h0.pow 10)).mul h52).mul h42)).sub ((((n24.mul (h2.pow 2)).mul h53).mul (h0.pow 10)).mul (h41.pow 3))).add (((((n72.mul (h2.pow 2)).mul h53).mul (h0.pow 10)).mul (h41.pow 2)).mul h42)).sub (((((n144.mul (h2.pow 2)).mul h53).mul (h0.pow 10)).mul h41).mul (h42.pow 2))).add ((((n48.mul (h2.pow 2)).mul h45).mul (h0.pow 10)).mul h52)).sub ((((n264.mul (h2.pow 2)).mul h54).mul (h0.pow 10)).mul (h41.pow 2))).add (((((n312.mul (h2.pow 2)).mul h54).mul (h0.pow 10)).mul h41).mul h42)).sub ((((n96.mul (h2.pow 2)).mul h54).mul (h0.pow 10)).mul (h42.pow 2))).add ((((n48.mul (h2.pow 2)).mul (h0.pow 10)).mul h55).mul h41)).sub ((((n48.mul (h2.pow 2)).mul (h0.pow 10)).mul h55).mul h42)).add ((((n1656.mul (h2.pow 2)).mul (h0.pow 10)).mul h52).mul (h41.pow 4))).sub (((((n1152.mul (h2.pow 2)).mul (h0.pow 10)).mul h52).mul (h41.pow 3)).mul h42)).add (((((n240.mul (h2.pow 2)).mul (h0.pow 10)).mul h52).mul (h41.pow 2)).mul (h42.pow 2))).add (f.ri.mul n0)
  have hit := v0.unique hr
  simp only [show ∀ d : ResidueField O, rf d 0 = 1 from fun _ => rfl,r1,r2,r3,r4,Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one] at hit
  linear_combination hit

end QSR.Integration.Ord.AxisField.Lower.Triple0ac
