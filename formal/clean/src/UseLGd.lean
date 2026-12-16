import FacetLGd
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

theorem resL_unfold (h : Ready u m) (r : Remaining) (i : K) :
    resLAt h r i=0+i*((((((8*(realInclusion m.a))*(δ (Vt h i)))*((k h)^4))*((Z h i)^2))+((((16*(realInclusion m.a))*(δ (δ (Vt h i))))*((k h)^4))*(Z h i)))-((((24*(realInclusion m.a))*((k h)^4))*(Vt h i))*((Z h i)^3))) := by
  have z : resLAt h r i = ((0:ℕ):K)+i*((((((((8:ℕ):K)*(realInclusion m.a))*(δ (Vt h i)))*((k h)^4))*((Z h i)^2))+((((((16:ℕ):K)*(realInclusion m.a))*(δ (δ (Vt h i))))*((k h)^4))*(Z h i)))-((((((24:ℕ):K)*(realInclusion m.a))*((k h)^4))*(Vt h i))*((Z h i)^3))) := rfl
  simpa only [Nat.cast_zero,Nat.cast_ofNat] using z

theorem resL_resize {F : Type} [Field F] (e γ i u0 u2 u41 u52 u53 u54 : F) :
    e^3*γ*(0+i*((((((8*u2)*u53)*(u0^4))*(u41^2))+((((16*u2)*u54)*(u0^4))*u41))-((((24*u2)*(u0^4))*u52)*(u41^3))))=0+i*((((((8*u2)*(γ*e^1*u53))*(u0^4))*((e*u41)^2))+((((16*u2)*(γ*e^2*u54))*(u0^4))*(e*u41)))-((((24*u2)*(u0^4))*(γ*e^0*u52))*((e*u41)^3))) := by
  ring

theorem resL_value (f : Origin h O e i κ ι) (r : Remaining) {γ : K} {v : ResidueField O}
    (xt : ReadAt h O e γ (Vt h i) v 1) (hr : Reduces O (e^3*γ*resLAt h r i) 0) :
    lin (putConstant f.co (m.a:ℂ)) κ ι v = 0 := by
  letI : CharZero (ResidueField O) := f.co.characteristic
  rw [resL_unfold,resL_resize e γ i (k h) (realInclusion m.a) (Z h i) (Vt h i) (δ (Vt h i)) (δ (δ (Vt h i)))] at hr
  have h0 := f.hk
  have h2 := f.co.specialize (m.a:ℂ)
  have h41 := f.zz
  have h52 := (xt.run f.toLocal 0).value
  have h53 := (xt.run f.toLocal 1).value
  have h54 := (xt.run f.toLocal 2).value
  have n0 := Reduces.zero O
  have n8 : Reduces O 8 8 := by simpa only [map_ofNat] using f.co.specialize (8:ℂ)
  have n16 : Reduces O 16 16 := by simpa only [map_ofNat] using f.co.specialize (16:ℂ)
  have n24 : Reduces O 24 24 := by simpa only [map_ofNat] using f.co.specialize (24:ℂ)
  have v0 := n0.add (f.ri.mul ((((((n8.mul h2).mul h53).mul (h0.pow 4)).mul (h41.pow 2)).add ((((n16.mul h2).mul h54).mul (h0.pow 4)).mul h41)).sub ((((n24.mul h2).mul (h0.pow 4)).mul h52).mul (h41.pow 3))))
  have hit := v0.unique hr
  simp only [show ∀ d : ResidueField O, rf d 0 = 1 from fun _ => rfl,show ∀ d : ResidueField O, rf d 1 = (d+(0:ℕ))*rf d 0 from fun _ => rfl,show ∀ d : ResidueField O, rf d 2 = (d+(1:ℕ))*rf d 1 from fun _ => rfl,show ∀ d : ResidueField O, rf d 3 = (d+(2:ℕ))*rf d 2 from fun _ => rfl,show ∀ d : ResidueField O, rf d 4 = (d+(3:ℕ))*rf d 3 from fun _ => rfl,Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one] at hit
  unfold lin
  linear_combination hit

end QSR.Integration.Ord.AxisField.Lower.ShearGd
