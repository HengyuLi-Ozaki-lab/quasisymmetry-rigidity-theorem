import CoreCGc
import PhysGc
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.ShearGc
open QSR.Target QSR.LocalJet Third IsLocalRing Fast PackT FaceZ ShearGb
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 280000000
set_option maxRecDepth 170000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K}
variable {e s t : K} {κ : ResidueField O}

theorem coreC_scale {F : Type} [Field F] (e s t χ τ u0 u2 u4 u41 u42 u43 u44 u45 u46 u47 u48 u52 u53 u54 u55 u56 u57 u58 : F)
    (ns : s≠0) (nt : t≠0) (eq : e=s*t)
    (ex : χ=s⁻¹*t⁻¹) (et : τ=1) :
    s^7*t^7*((((((((((((((((((((((((((((((((((((69120*(u2^3))*(u41^7))+((((15936*(u2^2))*u53)*(u0^2))*(u41^6)))-((((3776*(u2^2))*u54)*(u0^2))*(u41^5)))-((((1102*(u2^2))*(u0^2))*u55)*(u41^4)))+((((888*(u2^2))*(u0^2))*(u41^3))*u56))-((((92*(u2^2))*(u0^2))*(u41^2))*u57))-((((24*(u2^2))*(u0^2))*u41)*u58))+((((18080*u2)*u43)*(u0^4))*(u41^7)))-((((8356*u2)*u44)*(u0^4))*(u41^6)))+((((1956*u2)*(u53^2))*(u0^4))*(u41^5)))-(((((2196*u2)*u53)*u54)*(u0^4))*(u41^4)))-(((((1026*u2)*u53)*(u0^4))*u4)*(u41^6)))+(((((1848*u2)*u53)*(u0^4))*u55)*(u41^3)))+(((((2052*u2)*u53)*(u0^4))*u52)*(u41^6)))-(((((280*u2)*u53)*(u0^4))*(u41^2))*u56))-(((((144*u2)*u53)*(u0^4))*u41)*u57))+((((1550*u2)*u45)*(u0^4))*(u41^5)))-((((82*u2)*u46)*(u0^4))*(u41^4)))+((((1386*u2)*(u54^2))*(u0^4))*(u41^3)))-(((((978*u2)*u54)*(u0^4))*u4)*(u41^5)))-(((((560*u2)*u54)*(u0^4))*u55)*(u41^2)))+(((((1956*u2)*u54)*(u0^4))*u52)*(u41^5)))-(((((360*u2)*u54)*(u0^4))*u41)*u56))-((((88*u2)*u47)*(u0^4))*(u41^3)))+((((24*u2)*u48)*(u0^4))*(u41^2)))+(((((366*u2)*(u0^4))*u4)*u55)*(u41^4)))-(((((231*u2)*(u0^4))*u4)*(u41^3))*u56))+(((((28*u2)*(u0^4))*u4)*(u41^2))*u57))+(((((12*u2)*(u0^4))*u4)*u41)*u58))-((((240*u2)*(u0^4))*(u55^2))*u41))-(((((732*u2)*(u0^4))*u55)*u52)*(u41^4)))+(((((462*u2)*(u0^4))*u52)*(u41^3))*u56))-(((((56*u2)*(u0^4))*u52)*(u41^2))*u57))-(((((24*u2)*(u0^4))*u52)*u41)*u58))-((((18080*u2)*(u0^4))*(u41^8))*u42))=((((((((((((((((((((((((((((((((((((69120*(u2^3))*((e*u41)^7))+((((15936*(u2^2))*(τ*e^1*u53))*(u0^2))*((e*u41)^6)))-((((3776*(u2^2))*(τ*e^2*u54))*(u0^2))*((e*u41)^5)))-((((1102*(u2^2))*(u0^2))*(τ*e^3*u55))*((e*u41)^4)))+((((888*(u2^2))*(u0^2))*((e*u41)^3))*(τ*e^4*u56)))-((((92*(u2^2))*(u0^2))*((e*u41)^2))*(τ*e^5*u57)))-((((24*(u2^2))*(u0^2))*(e*u41))*(τ*e^6*u58)))+((((18080*u2)*(χ*e^1*u43))*(u0^4))*((e*u41)^7)))-((((8356*u2)*(χ*e^2*u44))*(u0^4))*((e*u41)^6)))+((((1956*u2)*((τ*e^1*u53)^2))*(u0^4))*((e*u41)^5)))-(((((2196*u2)*(τ*e^1*u53))*(τ*e^2*u54))*(u0^4))*((e*u41)^4)))-(((((1026*u2)*(τ*e^1*u53))*(u0^4))*u4)*((e*u41)^6)))+(((((1848*u2)*(τ*e^1*u53))*(u0^4))*(τ*e^3*u55))*((e*u41)^3)))+(((((2052*u2)*(τ*e^1*u53))*(u0^4))*(τ*e^0*u52))*((e*u41)^6)))-(((((280*u2)*(τ*e^1*u53))*(u0^4))*((e*u41)^2))*(τ*e^4*u56)))-(((((144*u2)*(τ*e^1*u53))*(u0^4))*(e*u41))*(τ*e^5*u57)))+((((1550*u2)*(χ*e^3*u45))*(u0^4))*((e*u41)^5)))-((((82*u2)*(χ*e^4*u46))*(u0^4))*((e*u41)^4)))+((((1386*u2)*((τ*e^2*u54)^2))*(u0^4))*((e*u41)^3)))-(((((978*u2)*(τ*e^2*u54))*(u0^4))*u4)*((e*u41)^5)))-(((((560*u2)*(τ*e^2*u54))*(u0^4))*(τ*e^3*u55))*((e*u41)^2)))+(((((1956*u2)*(τ*e^2*u54))*(u0^4))*(τ*e^0*u52))*((e*u41)^5)))-(((((360*u2)*(τ*e^2*u54))*(u0^4))*(e*u41))*(τ*e^4*u56)))-((((88*u2)*(χ*e^5*u47))*(u0^4))*((e*u41)^3)))+((((24*u2)*(χ*e^6*u48))*(u0^4))*((e*u41)^2)))+(((((366*u2)*(u0^4))*u4)*(τ*e^3*u55))*((e*u41)^4)))-(((((231*u2)*(u0^4))*u4)*((e*u41)^3))*(τ*e^4*u56)))+(((((28*u2)*(u0^4))*u4)*((e*u41)^2))*(τ*e^5*u57)))+(((((12*u2)*(u0^4))*u4)*(e*u41))*(τ*e^6*u58)))-((((240*u2)*(u0^4))*((τ*e^3*u55)^2))*(e*u41)))-(((((732*u2)*(u0^4))*(τ*e^3*u55))*(τ*e^0*u52))*((e*u41)^4)))+(((((462*u2)*(u0^4))*(τ*e^0*u52))*((e*u41)^3))*(τ*e^4*u56)))-(((((56*u2)*(u0^4))*(τ*e^0*u52))*((e*u41)^2))*(τ*e^5*u57)))-(((((24*u2)*(u0^4))*(τ*e^0*u52))*(e*u41))*(τ*e^6*u58)))-((((18080*u2)*(u0^4))*((e*u41)^8))*(χ*e^0*u42))) := by
  rw [eq,ex,et]
  field_simp
  ring

theorem coreC_value (r : Remaining) (rows : FieldRows h r)
    (g : Chart h O e κ) (f : Frame O s t (-1,0) (-1,0) (symbolW0q h r))
    (eq : e=s*t) {x y : ResidueField O}
    (xx : ReadAt h O e (s⁻¹*t⁻¹) (X h) (-1) x)
    (xt : ReadAt h O e (1) (torque h) 0 y)
    : -69120*(putConstant g.co (m.a:ℂ))^3=0 := by
  letI : CharZero (ResidueField O) := g.co.characteristic
  have u := coreC_face r rows f
  rw [coreC_read,coreC_scale e s t (s⁻¹*t⁻¹) (1) (k h) (realInclusion m.a) (realInclusion m.lam) (W h) (δ^[0] (X h)) (δ^[1] (X h)) (δ^[2] (X h)) (δ^[3] (X h)) (δ^[4] (X h)) (δ^[5] (X h)) (δ^[6] (X h)) (δ^[0] (torque h)) (δ^[1] (torque h)) (δ^[2] (torque h)) (δ^[3] (torque h)) (δ^[4] (torque h)) (δ^[5] (torque h)) (δ^[6] (torque h)) f.ns f.nt eq rfl rfl] at u
  have h0 := g.hk
  have h2 := g.co.specialize (m.a:ℂ)
  have h4 := g.co.specialize (m.lam:ℂ)
  have h41 := g.hw
  have h42 := (xx.run g 0).value
  have h43 := (xx.run g 1).value
  have h44 := (xx.run g 2).value
  have h45 := (xx.run g 3).value
  have h46 := (xx.run g 4).value
  have h47 := (xx.run g 5).value
  have h48 := (xx.run g 6).value
  have h52 := (xt.run g 0).value
  have h53 := (xt.run g 1).value
  have h54 := (xt.run g 2).value
  have h55 := (xt.run g 3).value
  have h56 := (xt.run g 4).value
  have h57 := (xt.run g 5).value
  have h58 := (xt.run g 6).value
  have n12 : Reduces O 12 12 := by simpa only [map_ofNat] using g.co.specialize (12:ℂ)
  have n24 : Reduces O 24 24 := by simpa only [map_ofNat] using g.co.specialize (24:ℂ)
  have n28 : Reduces O 28 28 := by simpa only [map_ofNat] using g.co.specialize (28:ℂ)
  have n56 : Reduces O 56 56 := by simpa only [map_ofNat] using g.co.specialize (56:ℂ)
  have n82 : Reduces O 82 82 := by simpa only [map_ofNat] using g.co.specialize (82:ℂ)
  have n88 : Reduces O 88 88 := by simpa only [map_ofNat] using g.co.specialize (88:ℂ)
  have n92 : Reduces O 92 92 := by simpa only [map_ofNat] using g.co.specialize (92:ℂ)
  have n144 : Reduces O 144 144 := by simpa only [map_ofNat] using g.co.specialize (144:ℂ)
  have n231 : Reduces O 231 231 := by simpa only [map_ofNat] using g.co.specialize (231:ℂ)
  have n240 : Reduces O 240 240 := by simpa only [map_ofNat] using g.co.specialize (240:ℂ)
  have n280 : Reduces O 280 280 := by simpa only [map_ofNat] using g.co.specialize (280:ℂ)
  have n360 : Reduces O 360 360 := by simpa only [map_ofNat] using g.co.specialize (360:ℂ)
  have n366 : Reduces O 366 366 := by simpa only [map_ofNat] using g.co.specialize (366:ℂ)
  have n462 : Reduces O 462 462 := by simpa only [map_ofNat] using g.co.specialize (462:ℂ)
  have n560 : Reduces O 560 560 := by simpa only [map_ofNat] using g.co.specialize (560:ℂ)
  have n732 : Reduces O 732 732 := by simpa only [map_ofNat] using g.co.specialize (732:ℂ)
  have n888 : Reduces O 888 888 := by simpa only [map_ofNat] using g.co.specialize (888:ℂ)
  have n978 : Reduces O 978 978 := by simpa only [map_ofNat] using g.co.specialize (978:ℂ)
  have n1026 : Reduces O 1026 1026 := by simpa only [map_ofNat] using g.co.specialize (1026:ℂ)
  have n1102 : Reduces O 1102 1102 := by simpa only [map_ofNat] using g.co.specialize (1102:ℂ)
  have n1386 : Reduces O 1386 1386 := by simpa only [map_ofNat] using g.co.specialize (1386:ℂ)
  have n1550 : Reduces O 1550 1550 := by simpa only [map_ofNat] using g.co.specialize (1550:ℂ)
  have n1848 : Reduces O 1848 1848 := by simpa only [map_ofNat] using g.co.specialize (1848:ℂ)
  have n1956 : Reduces O 1956 1956 := by simpa only [map_ofNat] using g.co.specialize (1956:ℂ)
  have n2052 : Reduces O 2052 2052 := by simpa only [map_ofNat] using g.co.specialize (2052:ℂ)
  have n2196 : Reduces O 2196 2196 := by simpa only [map_ofNat] using g.co.specialize (2196:ℂ)
  have n3776 : Reduces O 3776 3776 := by simpa only [map_ofNat] using g.co.specialize (3776:ℂ)
  have n8356 : Reduces O 8356 8356 := by simpa only [map_ofNat] using g.co.specialize (8356:ℂ)
  have n15936 : Reduces O 15936 15936 := by simpa only [map_ofNat] using g.co.specialize (15936:ℂ)
  have n18080 : Reduces O 18080 18080 := by simpa only [map_ofNat] using g.co.specialize (18080:ℂ)
  have n69120 : Reduces O 69120 69120 := by simpa only [map_ofNat] using g.co.specialize (69120:ℂ)
  have v0 := ((((((((((((((((((((((((((((((((((((n69120.mul (h2.pow 3)).mul (h41.pow 7)).add ((((n15936.mul (h2.pow 2)).mul h53).mul (h0.pow 2)).mul (h41.pow 6))).sub ((((n3776.mul (h2.pow 2)).mul h54).mul (h0.pow 2)).mul (h41.pow 5))).sub ((((n1102.mul (h2.pow 2)).mul (h0.pow 2)).mul h55).mul (h41.pow 4))).add ((((n888.mul (h2.pow 2)).mul (h0.pow 2)).mul (h41.pow 3)).mul h56)).sub ((((n92.mul (h2.pow 2)).mul (h0.pow 2)).mul (h41.pow 2)).mul h57)).sub ((((n24.mul (h2.pow 2)).mul (h0.pow 2)).mul h41).mul h58)).add ((((n18080.mul h2).mul h43).mul (h0.pow 4)).mul (h41.pow 7))).sub ((((n8356.mul h2).mul h44).mul (h0.pow 4)).mul (h41.pow 6))).add ((((n1956.mul h2).mul (h53.pow 2)).mul (h0.pow 4)).mul (h41.pow 5))).sub (((((n2196.mul h2).mul h53).mul h54).mul (h0.pow 4)).mul (h41.pow 4))).sub (((((n1026.mul h2).mul h53).mul (h0.pow 4)).mul h4).mul (h41.pow 6))).add (((((n1848.mul h2).mul h53).mul (h0.pow 4)).mul h55).mul (h41.pow 3))).add (((((n2052.mul h2).mul h53).mul (h0.pow 4)).mul h52).mul (h41.pow 6))).sub (((((n280.mul h2).mul h53).mul (h0.pow 4)).mul (h41.pow 2)).mul h56)).sub (((((n144.mul h2).mul h53).mul (h0.pow 4)).mul h41).mul h57)).add ((((n1550.mul h2).mul h45).mul (h0.pow 4)).mul (h41.pow 5))).sub ((((n82.mul h2).mul h46).mul (h0.pow 4)).mul (h41.pow 4))).add ((((n1386.mul h2).mul (h54.pow 2)).mul (h0.pow 4)).mul (h41.pow 3))).sub (((((n978.mul h2).mul h54).mul (h0.pow 4)).mul h4).mul (h41.pow 5))).sub (((((n560.mul h2).mul h54).mul (h0.pow 4)).mul h55).mul (h41.pow 2))).add (((((n1956.mul h2).mul h54).mul (h0.pow 4)).mul h52).mul (h41.pow 5))).sub (((((n360.mul h2).mul h54).mul (h0.pow 4)).mul h41).mul h56)).sub ((((n88.mul h2).mul h47).mul (h0.pow 4)).mul (h41.pow 3))).add ((((n24.mul h2).mul h48).mul (h0.pow 4)).mul (h41.pow 2))).add (((((n366.mul h2).mul (h0.pow 4)).mul h4).mul h55).mul (h41.pow 4))).sub (((((n231.mul h2).mul (h0.pow 4)).mul h4).mul (h41.pow 3)).mul h56)).add (((((n28.mul h2).mul (h0.pow 4)).mul h4).mul (h41.pow 2)).mul h57)).add (((((n12.mul h2).mul (h0.pow 4)).mul h4).mul h41).mul h58)).sub ((((n240.mul h2).mul (h0.pow 4)).mul (h55.pow 2)).mul h41)).sub (((((n732.mul h2).mul (h0.pow 4)).mul h55).mul h52).mul (h41.pow 4))).add (((((n462.mul h2).mul (h0.pow 4)).mul h52).mul (h41.pow 3)).mul h56)).sub (((((n56.mul h2).mul (h0.pow 4)).mul h52).mul (h41.pow 2)).mul h57)).sub (((((n24.mul h2).mul (h0.pow 4)).mul h52).mul h41).mul h58)).sub ((((n18080.mul h2).mul (h0.pow 4)).mul (h41.pow 8)).mul h42))
  have hit := v0.unique u
  simp only [show ∀ d : ResidueField O, rf d 0 = 1 from fun _ => rfl,show ∀ d : ResidueField O, rf d 1 = (d+(0:ℕ))*rf d 0 from fun _ => rfl,show ∀ d : ResidueField O, rf d 2 = (d+(1:ℕ))*rf d 1 from fun _ => rfl,show ∀ d : ResidueField O, rf d 3 = (d+(2:ℕ))*rf d 2 from fun _ => rfl,show ∀ d : ResidueField O, rf d 4 = (d+(3:ℕ))*rf d 3 from fun _ => rfl,show ∀ d : ResidueField O, rf d 5 = (d+(4:ℕ))*rf d 4 from fun _ => rfl,show ∀ d : ResidueField O, rf d 6 = (d+(5:ℕ))*rf d 5 from fun _ => rfl,Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one] at hit
  linear_combination hit

end QSR.Integration.Ord.AxisField.Lower.ShearGc
