import FacetGGd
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

theorem resG_unfold (h : Ready u m) (r : Remaining) (i : K) :
    resGAt h r i=((((((((((((((68*((realInclusion m.a)^2))*(realInclusion m.b))*((k h)^6))*(realInclusion m.lam))*((Z h i)^4))-((((272*((realInclusion m.a)^2))*((k h)^6))*(realInclusion (r.p₂ 0)))*((Z h i)^4)))-(((122*((realInclusion m.a)^2))*((k h)^6))*((Z h i)^4)))+((((58*((realInclusion m.a)^2))*((k h)^4))*((realInclusion m.lam)^2))*((Z h i)^4)))+(((((3*(realInclusion m.a))*(realInclusion m.b))*((k h)^8))*((realInclusion m.lam)^2))*((Z h i)^4)))+(((((136*(realInclusion m.a))*(realInclusion m.b))*((k h)^6))*(realInclusion (r.p₂ 2)))*((Z h i)^4)))-(((((12*(realInclusion m.a))*((k h)^8))*(realInclusion m.lam))*(realInclusion (r.p₂ 0)))*((Z h i)^4)))-((((12*(realInclusion m.a))*((k h)^8))*(realInclusion m.lam))*((Z h i)^4)))+((((6*(realInclusion m.a))*((k h)^6))*((realInclusion m.lam)^3))*((Z h i)^4)))+(((((6*(realInclusion m.b))*((k h)^8))*(realInclusion m.lam))*(realInclusion (r.p₂ 2)))*((Z h i)^4)))+i*((((((((((((((((((1276*((realInclusion m.a)^2))*(δ (Vt h i)))*((k h)^4))*((Z h i)^4))+((((524*((realInclusion m.a)^2))*(δ (δ (Vt h i))))*((k h)^4))*((Z h i)^3)))-((((744*((realInclusion m.a)^2))*((k h)^4))*(δ (δ (δ (Vt h i)))))*((Z h i)^2)))-((((348*((realInclusion m.a)^2))*((k h)^4))*(realInclusion (r.p₂ 1)))*((Z h i)^4)))-((((3540*((realInclusion m.a)^2))*((k h)^4))*(Vt h i))*((Z h i)^5)))-((((128*((realInclusion m.a)^2))*((k h)^4))*(Z h i))*(δ (δ (δ (δ (Vt h i)))))))-(((((138*(realInclusion m.a))*(δ (Vt h i)))*((k h)^6))*(realInclusion m.lam))*((Z h i)^4)))+(((((174*(realInclusion m.a))*(δ (δ (Vt h i))))*((k h)^6))*(realInclusion m.lam))*((Z h i)^3)))-(((((36*(realInclusion m.a))*((k h)^6))*(realInclusion m.lam))*(realInclusion (r.p₂ 1)))*((Z h i)^4)))+(((((90*(realInclusion m.a))*((k h)^6))*(realInclusion m.lam))*(Vt h i))*((Z h i)^5)))-(((((24*(realInclusion m.a))*((k h)^6))*(realInclusion m.lam))*(Z h i))*(δ (δ (δ (δ (Vt h i)))))))+((((36*(δ (Vt h i)))*((k h)^6))*(realInclusion (r.p₂ 2)))*((Z h i)^4)))-((((36*(δ (δ (Vt h i))))*((k h)^6))*(realInclusion (r.p₂ 2)))*((Z h i)^3)))-((((24*((k h)^6))*(δ (δ (δ (Vt h i)))))*(realInclusion (r.p₂ 2)))*((Z h i)^2)))-((((36*((k h)^6))*(realInclusion (r.p₂ 2)))*(Vt h i))*((Z h i)^5))) := by
  have z : resGAt h r i = ((((((((((((((((68:ℕ):K)*((realInclusion m.a)^2))*(realInclusion m.b))*((k h)^6))*(realInclusion m.lam))*((Z h i)^4))-((((((272:ℕ):K)*((realInclusion m.a)^2))*((k h)^6))*(realInclusion (r.p₂ 0)))*((Z h i)^4)))-(((((122:ℕ):K)*((realInclusion m.a)^2))*((k h)^6))*((Z h i)^4)))+((((((58:ℕ):K)*((realInclusion m.a)^2))*((k h)^4))*((realInclusion m.lam)^2))*((Z h i)^4)))+(((((((3:ℕ):K)*(realInclusion m.a))*(realInclusion m.b))*((k h)^8))*((realInclusion m.lam)^2))*((Z h i)^4)))+(((((((136:ℕ):K)*(realInclusion m.a))*(realInclusion m.b))*((k h)^6))*(realInclusion (r.p₂ 2)))*((Z h i)^4)))-(((((((12:ℕ):K)*(realInclusion m.a))*((k h)^8))*(realInclusion m.lam))*(realInclusion (r.p₂ 0)))*((Z h i)^4)))-((((((12:ℕ):K)*(realInclusion m.a))*((k h)^8))*(realInclusion m.lam))*((Z h i)^4)))+((((((6:ℕ):K)*(realInclusion m.a))*((k h)^6))*((realInclusion m.lam)^3))*((Z h i)^4)))+(((((((6:ℕ):K)*(realInclusion m.b))*((k h)^8))*(realInclusion m.lam))*(realInclusion (r.p₂ 2)))*((Z h i)^4)))+i*((((((((((((((((((((1276:ℕ):K)*((realInclusion m.a)^2))*(δ (Vt h i)))*((k h)^4))*((Z h i)^4))+((((((524:ℕ):K)*((realInclusion m.a)^2))*(δ (δ (Vt h i))))*((k h)^4))*((Z h i)^3)))-((((((744:ℕ):K)*((realInclusion m.a)^2))*((k h)^4))*(δ (δ (δ (Vt h i)))))*((Z h i)^2)))-((((((348:ℕ):K)*((realInclusion m.a)^2))*((k h)^4))*(realInclusion (r.p₂ 1)))*((Z h i)^4)))-((((((3540:ℕ):K)*((realInclusion m.a)^2))*((k h)^4))*(Vt h i))*((Z h i)^5)))-((((((128:ℕ):K)*((realInclusion m.a)^2))*((k h)^4))*(Z h i))*(δ (δ (δ (δ (Vt h i)))))))-(((((((138:ℕ):K)*(realInclusion m.a))*(δ (Vt h i)))*((k h)^6))*(realInclusion m.lam))*((Z h i)^4)))+(((((((174:ℕ):K)*(realInclusion m.a))*(δ (δ (Vt h i))))*((k h)^6))*(realInclusion m.lam))*((Z h i)^3)))-(((((((36:ℕ):K)*(realInclusion m.a))*((k h)^6))*(realInclusion m.lam))*(realInclusion (r.p₂ 1)))*((Z h i)^4)))+(((((((90:ℕ):K)*(realInclusion m.a))*((k h)^6))*(realInclusion m.lam))*(Vt h i))*((Z h i)^5)))-(((((((24:ℕ):K)*(realInclusion m.a))*((k h)^6))*(realInclusion m.lam))*(Z h i))*(δ (δ (δ (δ (Vt h i)))))))+((((((36:ℕ):K)*(δ (Vt h i)))*((k h)^6))*(realInclusion (r.p₂ 2)))*((Z h i)^4)))-((((((36:ℕ):K)*(δ (δ (Vt h i))))*((k h)^6))*(realInclusion (r.p₂ 2)))*((Z h i)^3)))-((((((24:ℕ):K)*((k h)^6))*(δ (δ (δ (Vt h i)))))*(realInclusion (r.p₂ 2)))*((Z h i)^2)))-((((((36:ℕ):K)*((k h)^6))*(realInclusion (r.p₂ 2)))*(Vt h i))*((Z h i)^5))) := rfl
  simpa only [Nat.cast_zero,Nat.cast_ofNat] using z

theorem resG_resize {F : Type} [Field F] (e i u0 u2 u3 u4 u6 u7 u8 u41 u52 u53 u54 u55 u56 : F) (ne : e≠0) :
    e^4*(((((((((((((((68*(u2^2))*u3)*(u0^6))*u4)*(u41^4))-((((272*(u2^2))*(u0^6))*u6)*(u41^4)))-(((122*(u2^2))*(u0^6))*(u41^4)))+((((58*(u2^2))*(u0^4))*(u4^2))*(u41^4)))+(((((3*u2)*u3)*(u0^8))*(u4^2))*(u41^4)))+(((((136*u2)*u3)*(u0^6))*u8)*(u41^4)))-(((((12*u2)*(u0^8))*u4)*u6)*(u41^4)))-((((12*u2)*(u0^8))*u4)*(u41^4)))+((((6*u2)*(u0^6))*(u4^3))*(u41^4)))+(((((6*u3)*(u0^8))*u4)*u8)*(u41^4)))+i*((((((((((((((((((1276*(u2^2))*u53)*(u0^4))*(u41^4))+((((524*(u2^2))*u54)*(u0^4))*(u41^3)))-((((744*(u2^2))*(u0^4))*u55)*(u41^2)))-((((348*(u2^2))*(u0^4))*u7)*(u41^4)))-((((3540*(u2^2))*(u0^4))*u52)*(u41^5)))-((((128*(u2^2))*(u0^4))*u41)*u56))-(((((138*u2)*u53)*(u0^6))*u4)*(u41^4)))+(((((174*u2)*u54)*(u0^6))*u4)*(u41^3)))-(((((36*u2)*(u0^6))*u4)*u7)*(u41^4)))+(((((90*u2)*(u0^6))*u4)*u52)*(u41^5)))-(((((24*u2)*(u0^6))*u4)*u41)*u56))+((((36*u53)*(u0^6))*u8)*(u41^4)))-((((36*u54)*(u0^6))*u8)*(u41^3)))-((((24*(u0^6))*u55)*u8)*(u41^2)))-((((36*(u0^6))*u8)*u52)*(u41^5))))=((((((((((((((68*(u2^2))*u3)*(u0^6))*u4)*((e*u41)^4))-((((272*(u2^2))*(u0^6))*u6)*((e*u41)^4)))-(((122*(u2^2))*(u0^6))*((e*u41)^4)))+((((58*(u2^2))*(u0^4))*(u4^2))*((e*u41)^4)))+(((((3*u2)*u3)*(u0^8))*(u4^2))*((e*u41)^4)))+(((((136*u2)*u3)*(u0^6))*u8)*((e*u41)^4)))-(((((12*u2)*(u0^8))*u4)*u6)*((e*u41)^4)))-((((12*u2)*(u0^8))*u4)*((e*u41)^4)))+((((6*u2)*(u0^6))*(u4^3))*((e*u41)^4)))+(((((6*u3)*(u0^8))*u4)*u8)*((e*u41)^4)))+i*((((((((((((((((((1276*(u2^2))*(e⁻¹*e^1*u53))*(u0^4))*((e*u41)^4))+((((524*(u2^2))*(e⁻¹*e^2*u54))*(u0^4))*((e*u41)^3)))-((((744*(u2^2))*(u0^4))*(e⁻¹*e^3*u55))*((e*u41)^2)))-((((348*(u2^2))*(u0^4))*u7)*((e*u41)^4)))-((((3540*(u2^2))*(u0^4))*(e⁻¹*e^0*u52))*((e*u41)^5)))-((((128*(u2^2))*(u0^4))*(e*u41))*(e⁻¹*e^4*u56)))-(((((138*u2)*(e⁻¹*e^1*u53))*(u0^6))*u4)*((e*u41)^4)))+(((((174*u2)*(e⁻¹*e^2*u54))*(u0^6))*u4)*((e*u41)^3)))-(((((36*u2)*(u0^6))*u4)*u7)*((e*u41)^4)))+(((((90*u2)*(u0^6))*u4)*(e⁻¹*e^0*u52))*((e*u41)^5)))-(((((24*u2)*(u0^6))*u4)*(e*u41))*(e⁻¹*e^4*u56)))+((((36*(e⁻¹*e^1*u53))*(u0^6))*u8)*((e*u41)^4)))-((((36*(e⁻¹*e^2*u54))*(u0^6))*u8)*((e*u41)^3)))-((((24*(u0^6))*(e⁻¹*e^3*u55))*u8)*((e*u41)^2)))-((((36*(u0^6))*u8)*(e⁻¹*e^0*u52))*((e*u41)^5))) := by
  field_simp
  ring

theorem resG_value (f : Origin h O e i κ ι) (r : Remaining) (rows : FieldRows h r)
    {v : ResidueField O} (hv : Reduces O (Vt h i/e) v) :
    relG (putConstant f.co (m.a:ℂ)) (putConstant f.co (m.b:ℂ)) (putConstant f.co (m.lam:ℂ))
      (putConstant f.co (r.p₂ 0:ℂ)) (putConstant f.co (r.p₂ 1:ℂ)) (putConstant f.co (r.p₂ 2:ℂ))
      κ ι v = 0 := by
  letI : CharZero (ResidueField O) := f.co.characteristic
  have xt := ratio f.toLocal f.mv hv
  have hr := resG_Read r rows f (as_member hv)
  rw [resG_unfold,resG_resize e i (k h) (realInclusion m.a) (realInclusion m.b) (realInclusion m.lam) (realInclusion (r.p₂ 0)) (realInclusion (r.p₂ 1)) (realInclusion (r.p₂ 2)) (Z h i) (Vt h i) (δ (Vt h i)) (δ (δ (Vt h i))) (δ (δ (δ (Vt h i)))) (δ (δ (δ (δ (Vt h i))))) f.ne] at hr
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
  have h56 := (xt.run f.toLocal 4).value
  have n3 : Reduces O 3 3 := by simpa only [map_ofNat] using f.co.specialize (3:ℂ)
  have n6 : Reduces O 6 6 := by simpa only [map_ofNat] using f.co.specialize (6:ℂ)
  have n12 : Reduces O 12 12 := by simpa only [map_ofNat] using f.co.specialize (12:ℂ)
  have n24 : Reduces O 24 24 := by simpa only [map_ofNat] using f.co.specialize (24:ℂ)
  have n36 : Reduces O 36 36 := by simpa only [map_ofNat] using f.co.specialize (36:ℂ)
  have n58 : Reduces O 58 58 := by simpa only [map_ofNat] using f.co.specialize (58:ℂ)
  have n68 : Reduces O 68 68 := by simpa only [map_ofNat] using f.co.specialize (68:ℂ)
  have n90 : Reduces O 90 90 := by simpa only [map_ofNat] using f.co.specialize (90:ℂ)
  have n122 : Reduces O 122 122 := by simpa only [map_ofNat] using f.co.specialize (122:ℂ)
  have n128 : Reduces O 128 128 := by simpa only [map_ofNat] using f.co.specialize (128:ℂ)
  have n136 : Reduces O 136 136 := by simpa only [map_ofNat] using f.co.specialize (136:ℂ)
  have n138 : Reduces O 138 138 := by simpa only [map_ofNat] using f.co.specialize (138:ℂ)
  have n174 : Reduces O 174 174 := by simpa only [map_ofNat] using f.co.specialize (174:ℂ)
  have n272 : Reduces O 272 272 := by simpa only [map_ofNat] using f.co.specialize (272:ℂ)
  have n348 : Reduces O 348 348 := by simpa only [map_ofNat] using f.co.specialize (348:ℂ)
  have n524 : Reduces O 524 524 := by simpa only [map_ofNat] using f.co.specialize (524:ℂ)
  have n744 : Reduces O 744 744 := by simpa only [map_ofNat] using f.co.specialize (744:ℂ)
  have n1276 : Reduces O 1276 1276 := by simpa only [map_ofNat] using f.co.specialize (1276:ℂ)
  have n3540 : Reduces O 3540 3540 := by simpa only [map_ofNat] using f.co.specialize (3540:ℂ)
  have v0 := ((((((((((((((n68.mul (h2.pow 2)).mul h3).mul (h0.pow 6)).mul h4).mul (h41.pow 4)).sub ((((n272.mul (h2.pow 2)).mul (h0.pow 6)).mul h6).mul (h41.pow 4))).sub (((n122.mul (h2.pow 2)).mul (h0.pow 6)).mul (h41.pow 4))).add ((((n58.mul (h2.pow 2)).mul (h0.pow 4)).mul (h4.pow 2)).mul (h41.pow 4))).add (((((n3.mul h2).mul h3).mul (h0.pow 8)).mul (h4.pow 2)).mul (h41.pow 4))).add (((((n136.mul h2).mul h3).mul (h0.pow 6)).mul h8).mul (h41.pow 4))).sub (((((n12.mul h2).mul (h0.pow 8)).mul h4).mul h6).mul (h41.pow 4))).sub ((((n12.mul h2).mul (h0.pow 8)).mul h4).mul (h41.pow 4))).add ((((n6.mul h2).mul (h0.pow 6)).mul (h4.pow 3)).mul (h41.pow 4))).add (((((n6.mul h3).mul (h0.pow 8)).mul h4).mul h8).mul (h41.pow 4))).add (f.ri.mul ((((((((((((((((((n1276.mul (h2.pow 2)).mul h53).mul (h0.pow 4)).mul (h41.pow 4)).add ((((n524.mul (h2.pow 2)).mul h54).mul (h0.pow 4)).mul (h41.pow 3))).sub ((((n744.mul (h2.pow 2)).mul (h0.pow 4)).mul h55).mul (h41.pow 2))).sub ((((n348.mul (h2.pow 2)).mul (h0.pow 4)).mul h7).mul (h41.pow 4))).sub ((((n3540.mul (h2.pow 2)).mul (h0.pow 4)).mul h52).mul (h41.pow 5))).sub ((((n128.mul (h2.pow 2)).mul (h0.pow 4)).mul h41).mul h56)).sub (((((n138.mul h2).mul h53).mul (h0.pow 6)).mul h4).mul (h41.pow 4))).add (((((n174.mul h2).mul h54).mul (h0.pow 6)).mul h4).mul (h41.pow 3))).sub (((((n36.mul h2).mul (h0.pow 6)).mul h4).mul h7).mul (h41.pow 4))).add (((((n90.mul h2).mul (h0.pow 6)).mul h4).mul h52).mul (h41.pow 5))).sub (((((n24.mul h2).mul (h0.pow 6)).mul h4).mul h41).mul h56)).add ((((n36.mul h53).mul (h0.pow 6)).mul h8).mul (h41.pow 4))).sub ((((n36.mul h54).mul (h0.pow 6)).mul h8).mul (h41.pow 3))).sub ((((n24.mul (h0.pow 6)).mul h55).mul h8).mul (h41.pow 2))).sub ((((n36.mul (h0.pow 6)).mul h8).mul h52).mul (h41.pow 5))))
  have hit := v0.unique hr
  simp only [show ∀ d : ResidueField O, rf d 0 = 1 from fun _ => rfl,show ∀ d : ResidueField O, rf d 1 = (d+(0:ℕ))*rf d 0 from fun _ => rfl,show ∀ d : ResidueField O, rf d 2 = (d+(1:ℕ))*rf d 1 from fun _ => rfl,show ∀ d : ResidueField O, rf d 3 = (d+(2:ℕ))*rf d 2 from fun _ => rfl,show ∀ d : ResidueField O, rf d 4 = (d+(3:ℕ))*rf d 3 from fun _ => rfl,Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one] at hit
  unfold relG
  linear_combination hit

end QSR.Integration.Ord.AxisField.Lower.ShearGd
