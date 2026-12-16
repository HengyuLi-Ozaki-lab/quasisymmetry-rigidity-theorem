import FacetHGd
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

theorem resH_unfold (h : Ready u m) (r : Remaining) (i : K) :
    resHAt h r i=(((((((((-12)*(realInclusion m.a))*(δ (Vt h i)))*((k h)^4))*((Z h i)^3))-((((132*(realInclusion m.a))*(δ (δ (Vt h i))))*((k h)^4))*((Z h i)^2)))+((((24*(realInclusion m.a))*((k h)^4))*(δ (δ (δ (Vt h i)))))*(Z h i)))-((((144*(realInclusion m.a))*((k h)^4))*(realInclusion (r.p₂ 1)))*((Z h i)^3)))+((((828*(realInclusion m.a))*((k h)^4))*(Vt h i))*((Z h i)^4)))+i*(((((((((3*(realInclusion m.a))*(realInclusion m.b))*((k h)^6))*(realInclusion m.lam))*((Z h i)^3))-((((12*(realInclusion m.a))*((k h)^6))*(realInclusion (r.p₂ 0)))*((Z h i)^3)))+(((18*(realInclusion m.a))*((k h)^6))*((Z h i)^3)))-((((24*(realInclusion m.a))*((k h)^4))*((realInclusion m.lam)^2))*((Z h i)^3)))+((((6*(realInclusion m.b))*((k h)^6))*(realInclusion (r.p₂ 2)))*((Z h i)^3))) := by
  have z : resHAt h r i = (((((((((-((12:ℕ):K))*(realInclusion m.a))*(δ (Vt h i)))*((k h)^4))*((Z h i)^3))-((((((132:ℕ):K)*(realInclusion m.a))*(δ (δ (Vt h i))))*((k h)^4))*((Z h i)^2)))+((((((24:ℕ):K)*(realInclusion m.a))*((k h)^4))*(δ (δ (δ (Vt h i)))))*(Z h i)))-((((((144:ℕ):K)*(realInclusion m.a))*((k h)^4))*(realInclusion (r.p₂ 1)))*((Z h i)^3)))+((((((828:ℕ):K)*(realInclusion m.a))*((k h)^4))*(Vt h i))*((Z h i)^4)))+i*(((((((((((3:ℕ):K)*(realInclusion m.a))*(realInclusion m.b))*((k h)^6))*(realInclusion m.lam))*((Z h i)^3))-((((((12:ℕ):K)*(realInclusion m.a))*((k h)^6))*(realInclusion (r.p₂ 0)))*((Z h i)^3)))+(((((18:ℕ):K)*(realInclusion m.a))*((k h)^6))*((Z h i)^3)))-((((((24:ℕ):K)*(realInclusion m.a))*((k h)^4))*((realInclusion m.lam)^2))*((Z h i)^3)))+((((((6:ℕ):K)*(realInclusion m.b))*((k h)^6))*(realInclusion (r.p₂ 2)))*((Z h i)^3))) := rfl
  simpa only [Nat.cast_zero,Nat.cast_ofNat] using z

theorem resH_resize {F : Type} [Field F] (e i u0 u2 u3 u4 u6 u7 u8 u41 u52 u53 u54 u55 : F) (ne : e≠0) :
    e^3*((((((((((-12)*u2)*u53)*(u0^4))*(u41^3))-((((132*u2)*u54)*(u0^4))*(u41^2)))+((((24*u2)*(u0^4))*u55)*u41))-((((144*u2)*(u0^4))*u7)*(u41^3)))+((((828*u2)*(u0^4))*u52)*(u41^4)))+i*(((((((((3*u2)*u3)*(u0^6))*u4)*(u41^3))-((((12*u2)*(u0^6))*u6)*(u41^3)))+(((18*u2)*(u0^6))*(u41^3)))-((((24*u2)*(u0^4))*(u4^2))*(u41^3)))+((((6*u3)*(u0^6))*u8)*(u41^3))))=(((((((((-12)*u2)*(e⁻¹*e^1*u53))*(u0^4))*((e*u41)^3))-((((132*u2)*(e⁻¹*e^2*u54))*(u0^4))*((e*u41)^2)))+((((24*u2)*(u0^4))*(e⁻¹*e^3*u55))*(e*u41)))-((((144*u2)*(u0^4))*u7)*((e*u41)^3)))+((((828*u2)*(u0^4))*(e⁻¹*e^0*u52))*((e*u41)^4)))+i*(((((((((3*u2)*u3)*(u0^6))*u4)*((e*u41)^3))-((((12*u2)*(u0^6))*u6)*((e*u41)^3)))+(((18*u2)*(u0^6))*((e*u41)^3)))-((((24*u2)*(u0^4))*(u4^2))*((e*u41)^3)))+((((6*u3)*(u0^6))*u8)*((e*u41)^3))) := by
  field_simp
  ring

theorem resH_value (f : Origin h O e i κ ι) (r : Remaining) (rows : FieldRows h r)
    {v : ResidueField O} (hv : Reduces O (Vt h i/e) v) :
    relH (putConstant f.co (m.a:ℂ)) (putConstant f.co (m.b:ℂ)) (putConstant f.co (m.lam:ℂ))
      (putConstant f.co (r.p₂ 0:ℂ)) (putConstant f.co (r.p₂ 1:ℂ)) (putConstant f.co (r.p₂ 2:ℂ))
      κ ι v = 0 := by
  letI : CharZero (ResidueField O) := f.co.characteristic
  have xt := ratio f.toLocal f.mv hv
  have hr := resH_Read r rows f (as_member hv)
  rw [resH_unfold,resH_resize e i (k h) (realInclusion m.a) (realInclusion m.b) (realInclusion m.lam) (realInclusion (r.p₂ 0)) (realInclusion (r.p₂ 1)) (realInclusion (r.p₂ 2)) (Z h i) (Vt h i) (δ (Vt h i)) (δ (δ (Vt h i))) (δ (δ (δ (Vt h i)))) f.ne] at hr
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
  have h55 := (xt.run f.toLocal 3).value
  have n3 : Reduces O 3 3 := by simpa only [map_ofNat] using f.co.specialize (3:ℂ)
  have n6 : Reduces O 6 6 := by simpa only [map_ofNat] using f.co.specialize (6:ℂ)
  have n12 : Reduces O 12 12 := by simpa only [map_ofNat] using f.co.specialize (12:ℂ)
  have n18 : Reduces O 18 18 := by simpa only [map_ofNat] using f.co.specialize (18:ℂ)
  have n24 : Reduces O 24 24 := by simpa only [map_ofNat] using f.co.specialize (24:ℂ)
  have n132 : Reduces O 132 132 := by simpa only [map_ofNat] using f.co.specialize (132:ℂ)
  have n144 : Reduces O 144 144 := by simpa only [map_ofNat] using f.co.specialize (144:ℂ)
  have n828 : Reduces O 828 828 := by simpa only [map_ofNat] using f.co.specialize (828:ℂ)
  have v0 := (((((((((n12.neg).mul h2).mul h53).mul (h0.pow 4)).mul (h41.pow 3)).sub ((((n132.mul h2).mul h54).mul (h0.pow 4)).mul (h41.pow 2))).add ((((n24.mul h2).mul (h0.pow 4)).mul h55).mul h41)).sub ((((n144.mul h2).mul (h0.pow 4)).mul h7).mul (h41.pow 3))).add ((((n828.mul h2).mul (h0.pow 4)).mul h52).mul (h41.pow 4))).add (f.ri.mul (((((((((n3.mul h2).mul h3).mul (h0.pow 6)).mul h4).mul (h41.pow 3)).sub ((((n12.mul h2).mul (h0.pow 6)).mul h6).mul (h41.pow 3))).add (((n18.mul h2).mul (h0.pow 6)).mul (h41.pow 3))).sub ((((n24.mul h2).mul (h0.pow 4)).mul (h4.pow 2)).mul (h41.pow 3))).add ((((n6.mul h3).mul (h0.pow 6)).mul h8).mul (h41.pow 3))))
  have hit := v0.unique hr
  simp only [show ∀ d : ResidueField O, rf d 0 = 1 from fun _ => rfl,show ∀ d : ResidueField O, rf d 1 = (d+(0:ℕ))*rf d 0 from fun _ => rfl,show ∀ d : ResidueField O, rf d 2 = (d+(1:ℕ))*rf d 1 from fun _ => rfl,show ∀ d : ResidueField O, rf d 3 = (d+(2:ℕ))*rf d 2 from fun _ => rfl,show ∀ d : ResidueField O, rf d 4 = (d+(3:ℕ))*rf d 3 from fun _ => rfl,Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one] at hit
  unfold relH
  linear_combination hit-κ^4*(putConstant f.co (m.a:ℂ))*(144*putConstant f.co (r.p₂ 1:ℂ)+816*v)*f.sqi

end QSR.Integration.Ord.AxisField.Lower.ShearGd
