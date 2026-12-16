import FacetRGd
import AlgebraGd
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.ShearGd
open QSR.Target QSR.LocalJet Third IsLocalRing Fast PackT FaceZ ShearGc
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 280000000
set_option maxRecDepth 170000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K}
variable {e i s t : K} {κ ι : ResidueField O}

theorem resR_unfold (h : Ready u m) (r : Remaining) (i : K) :
    resRAt h r i=(((((((((realInclusion m.a)*(realInclusion m.b))*((k h)^6))*(realInclusion m.lam))*((Z h i)^2))-((((4*(realInclusion m.a))*((k h)^6))*(realInclusion (r.p₂ 0)))*((Z h i)^2)))-(((4*(realInclusion m.a))*((k h)^6))*((Z h i)^2)))+((((2*(realInclusion m.a))*((k h)^4))*((realInclusion m.lam)^2))*((Z h i)^2)))+((((2*(realInclusion m.b))*((k h)^6))*(realInclusion (r.p₂ 2)))*((Z h i)^2)))+i*(((((((8*(realInclusion m.a))*(δ (Vt h i)))*((k h)^4))*((Z h i)^2))+((((16*(realInclusion m.a))*(δ (δ (Vt h i))))*((k h)^4))*(Z h i)))-((((12*(realInclusion m.a))*((k h)^4))*(realInclusion (r.p₂ 1)))*((Z h i)^2)))-((((24*(realInclusion m.a))*((k h)^4))*(Vt h i))*((Z h i)^3))) := by
  have z : resRAt h r i = (((((((((realInclusion m.a)*(realInclusion m.b))*((k h)^6))*(realInclusion m.lam))*((Z h i)^2))-((((((4:ℕ):K)*(realInclusion m.a))*((k h)^6))*(realInclusion (r.p₂ 0)))*((Z h i)^2)))-(((((4:ℕ):K)*(realInclusion m.a))*((k h)^6))*((Z h i)^2)))+((((((2:ℕ):K)*(realInclusion m.a))*((k h)^4))*((realInclusion m.lam)^2))*((Z h i)^2)))+((((((2:ℕ):K)*(realInclusion m.b))*((k h)^6))*(realInclusion (r.p₂ 2)))*((Z h i)^2)))+i*(((((((((8:ℕ):K)*(realInclusion m.a))*(δ (Vt h i)))*((k h)^4))*((Z h i)^2))+((((((16:ℕ):K)*(realInclusion m.a))*(δ (δ (Vt h i))))*((k h)^4))*(Z h i)))-((((((12:ℕ):K)*(realInclusion m.a))*((k h)^4))*(realInclusion (r.p₂ 1)))*((Z h i)^2)))-((((((24:ℕ):K)*(realInclusion m.a))*((k h)^4))*(Vt h i))*((Z h i)^3))) := rfl
  simpa only [Nat.cast_zero,Nat.cast_ofNat] using z

theorem resR_resize {F : Type} [Field F] (e i u0 u2 u3 u4 u6 u7 u8 u41 u52 u53 u54 : F) (ne : e≠0) :
    e^2*(((((((((u2*u3)*(u0^6))*u4)*(u41^2))-((((4*u2)*(u0^6))*u6)*(u41^2)))-(((4*u2)*(u0^6))*(u41^2)))+((((2*u2)*(u0^4))*(u4^2))*(u41^2)))+((((2*u3)*(u0^6))*u8)*(u41^2)))+i*(((((((8*u2)*u53)*(u0^4))*(u41^2))+((((16*u2)*u54)*(u0^4))*u41))-((((12*u2)*(u0^4))*u7)*(u41^2)))-((((24*u2)*(u0^4))*u52)*(u41^3))))=((((((((u2*u3)*(u0^6))*u4)*((e*u41)^2))-((((4*u2)*(u0^6))*u6)*((e*u41)^2)))-(((4*u2)*(u0^6))*((e*u41)^2)))+((((2*u2)*(u0^4))*(u4^2))*((e*u41)^2)))+((((2*u3)*(u0^6))*u8)*((e*u41)^2)))+i*(((((((8*u2)*(e⁻¹*e^1*u53))*(u0^4))*((e*u41)^2))+((((16*u2)*(e⁻¹*e^2*u54))*(u0^4))*(e*u41)))-((((12*u2)*(u0^4))*u7)*((e*u41)^2)))-((((24*u2)*(u0^4))*(e⁻¹*e^0*u52))*((e*u41)^3))) := by
  field_simp
  ring

theorem resR_value (f : Origin h O e i κ ι) (r : Remaining) (rows : FieldRows h r)
    {v : ResidueField O} (hv : Reduces O (Vt h i/e) v) :
    relR (putConstant f.co (m.a:ℂ)) (putConstant f.co (m.b:ℂ)) (putConstant f.co (m.lam:ℂ))
      (putConstant f.co (r.p₂ 0:ℂ)) (putConstant f.co (r.p₂ 1:ℂ)) (putConstant f.co (r.p₂ 2:ℂ))
      κ ι v = 0 := by
  letI : CharZero (ResidueField O) := f.co.characteristic
  have xt := ratio f.toLocal f.mv hv
  have hr := resR_Read r rows f (as_member hv)
  rw [resR_unfold,resR_resize e i (k h) (realInclusion m.a) (realInclusion m.b) (realInclusion m.lam) (realInclusion (r.p₂ 0)) (realInclusion (r.p₂ 1)) (realInclusion (r.p₂ 2)) (Z h i) (Vt h i) (δ (Vt h i)) (δ (δ (Vt h i))) f.ne] at hr
  have h0 := f.hk
  have h2 := f.co.specialize (m.a:ℂ)
  have h3 := f.co.specialize (m.b:ℂ)
  have h4 := f.co.specialize (m.lam:ℂ)
  have h6 := f.co.specialize (r.p₂ 0:ℂ)
  have h7 := f.co.specialize (r.p₂ 1:ℂ)
  have h8 := f.co.specialize (r.p₂ 2:ℂ)
  have h41 := f.zz
  have h52 := (xt.run f.toLocal 0).value
  have h53 := (xt.run f.toLocal 1).value
  have h54 := (xt.run f.toLocal 2).value
  have n2 : Reduces O 2 2 := by simpa only [map_ofNat] using f.co.specialize (2:ℂ)
  have n4 : Reduces O 4 4 := by simpa only [map_ofNat] using f.co.specialize (4:ℂ)
  have n8 : Reduces O 8 8 := by simpa only [map_ofNat] using f.co.specialize (8:ℂ)
  have n12 : Reduces O 12 12 := by simpa only [map_ofNat] using f.co.specialize (12:ℂ)
  have n16 : Reduces O 16 16 := by simpa only [map_ofNat] using f.co.specialize (16:ℂ)
  have n24 : Reduces O 24 24 := by simpa only [map_ofNat] using f.co.specialize (24:ℂ)
  have v0 := ((((((((h2.mul h3).mul (h0.pow 6)).mul h4).mul (h41.pow 2)).sub ((((n4.mul h2).mul (h0.pow 6)).mul h6).mul (h41.pow 2))).sub (((n4.mul h2).mul (h0.pow 6)).mul (h41.pow 2))).add ((((n2.mul h2).mul (h0.pow 4)).mul (h4.pow 2)).mul (h41.pow 2))).add ((((n2.mul h3).mul (h0.pow 6)).mul h8).mul (h41.pow 2))).add (f.ri.mul (((((((n8.mul h2).mul h53).mul (h0.pow 4)).mul (h41.pow 2)).add ((((n16.mul h2).mul h54).mul (h0.pow 4)).mul h41)).sub ((((n12.mul h2).mul (h0.pow 4)).mul h7).mul (h41.pow 2))).sub ((((n24.mul h2).mul (h0.pow 4)).mul h52).mul (h41.pow 3))))
  have hit := v0.unique hr
  simp only [show ∀ d : ResidueField O, rf d 0 = 1 from fun _ => rfl,show ∀ d : ResidueField O, rf d 1 = (d+(0:ℕ))*rf d 0 from fun _ => rfl,show ∀ d : ResidueField O, rf d 2 = (d+(1:ℕ))*rf d 1 from fun _ => rfl,show ∀ d : ResidueField O, rf d 3 = (d+(2:ℕ))*rf d 2 from fun _ => rfl,show ∀ d : ResidueField O, rf d 4 = (d+(3:ℕ))*rf d 3 from fun _ => rfl,Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one] at hit
  unfold relR
  linear_combination hit

end QSR.Integration.Ord.AxisField.Lower.ShearGd
