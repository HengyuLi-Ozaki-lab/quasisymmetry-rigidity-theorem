import LeadHGc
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

theorem leadH_scale {F : Type} [Field F] (e s t χ τ u41 u42 u43 u44 u45 u52 u53 u54 u55 : F)
    (ns : s≠0) (nt : t≠0) (eq : e=s*t)
    (ex : χ=s*t) (et : τ=s*t) :
    s^5*t^5*(((((((((((((((((((((((((((((8*u43)*u53)*u41)-(((8*u43)*u53)*u42))-((4*u43)*u54))+(((18*u43)*u52)*(u41^2)))-((((24*u43)*u52)*u41)*u42))+(((16*u43)*u52)*(u42^2)))+((4*u44)*u53))-(((10*u44)*u52)*u41))-((8*(u53^2))*u52))+(((6*u53)*(u52^2))*u41))+(((16*u53)*(u52^2))*u42))+((24*u53)*(u41^3)))-(((46*u53)*(u41^2))*u42))+(((14*u53)*u41)*(u42^2)))+((4*u45)*u52))-((8*u54)*(u52^2)))-((22*u54)*(u41^2)))+(((26*u54)*u41)*u42))-((8*u54)*(u42^2)))+((4*u55)*u41))-((4*u55)*u42))-((6*(u52^3))*(u41^2)))-(((4*(u52^3))*u41)*u42))+((56*u52)*(u41^4)))-(((16*u52)*(u41^3))*u42))+(((18*u52)*(u41^2))*(u42^2)))-(((4*u52)*u41)*(u42^3)))=(((((((((((((((((((((((((((((8*(χ*e^1*u43))*(τ*e^1*u53))*(e*u41))-(((8*(χ*e^1*u43))*(τ*e^1*u53))*(χ*e^0*u42)))-((4*(χ*e^1*u43))*(τ*e^2*u54)))+(((18*(χ*e^1*u43))*(τ*e^0*u52))*((e*u41)^2)))-((((24*(χ*e^1*u43))*(τ*e^0*u52))*(e*u41))*(χ*e^0*u42)))+(((16*(χ*e^1*u43))*(τ*e^0*u52))*((χ*e^0*u42)^2)))+((4*(χ*e^2*u44))*(τ*e^1*u53)))-(((10*(χ*e^2*u44))*(τ*e^0*u52))*(e*u41)))-((8*((τ*e^1*u53)^2))*(τ*e^0*u52)))+(((6*(τ*e^1*u53))*((τ*e^0*u52)^2))*(e*u41)))+(((16*(τ*e^1*u53))*((τ*e^0*u52)^2))*(χ*e^0*u42)))+((24*(τ*e^1*u53))*((e*u41)^3)))-(((46*(τ*e^1*u53))*((e*u41)^2))*(χ*e^0*u42)))+(((14*(τ*e^1*u53))*(e*u41))*((χ*e^0*u42)^2)))+((4*(χ*e^3*u45))*(τ*e^0*u52)))-((8*(τ*e^2*u54))*((τ*e^0*u52)^2)))-((22*(τ*e^2*u54))*((e*u41)^2)))+(((26*(τ*e^2*u54))*(e*u41))*(χ*e^0*u42)))-((8*(τ*e^2*u54))*((χ*e^0*u42)^2)))+((4*(τ*e^3*u55))*(e*u41)))-((4*(τ*e^3*u55))*(χ*e^0*u42)))-((6*((τ*e^0*u52)^3))*((e*u41)^2)))-(((4*((τ*e^0*u52)^3))*(e*u41))*(χ*e^0*u42)))+((56*(τ*e^0*u52))*((e*u41)^4)))-(((16*(τ*e^0*u52))*((e*u41)^3))*(χ*e^0*u42)))+(((18*(τ*e^0*u52))*((e*u41)^2))*((χ*e^0*u42)^2)))-(((4*(τ*e^0*u52))*(e*u41))*((χ*e^0*u42)^3))) := by
  rw [eq,ex,et]
  ring

theorem leadH_value (r : Remaining) (rows : FieldRows h r)
    (g : Chart h O e κ) (f : Frame O s t (1,1) (1,1) (symbolW0q h r))
    (eq : e=s*t) {y : ResidueField O}
    (xx : ReadAt h O e (s*t) (X h) 1 0)
    (xt : ReadAt h O e (s*t) (torque h) 1 y)
    : -36*y*(y^2+1)=0 := by
  letI : CharZero (ResidueField O) := g.co.characteristic
  have u := leadH_face r rows f
  rw [leadH_read,leadH_scale e s t (s*t) (s*t) (W h) (δ^[0] (X h)) (δ^[1] (X h)) (δ^[2] (X h)) (δ^[3] (X h)) (δ^[0] (torque h)) (δ^[1] (torque h)) (δ^[2] (torque h)) (δ^[3] (torque h)) f.ns f.nt eq rfl rfl] at u
  have h41 := g.hw
  have h42 := (xx.run g 0).value
  have h43 := (xx.run g 1).value
  have h44 := (xx.run g 2).value
  have h45 := (xx.run g 3).value
  have h52 := (xt.run g 0).value
  have h53 := (xt.run g 1).value
  have h54 := (xt.run g 2).value
  have h55 := (xt.run g 3).value
  have n4 : Reduces O 4 4 := by simpa only [map_ofNat] using g.co.specialize (4:ℂ)
  have n6 : Reduces O 6 6 := by simpa only [map_ofNat] using g.co.specialize (6:ℂ)
  have n8 : Reduces O 8 8 := by simpa only [map_ofNat] using g.co.specialize (8:ℂ)
  have n10 : Reduces O 10 10 := by simpa only [map_ofNat] using g.co.specialize (10:ℂ)
  have n14 : Reduces O 14 14 := by simpa only [map_ofNat] using g.co.specialize (14:ℂ)
  have n16 : Reduces O 16 16 := by simpa only [map_ofNat] using g.co.specialize (16:ℂ)
  have n18 : Reduces O 18 18 := by simpa only [map_ofNat] using g.co.specialize (18:ℂ)
  have n22 : Reduces O 22 22 := by simpa only [map_ofNat] using g.co.specialize (22:ℂ)
  have n24 : Reduces O 24 24 := by simpa only [map_ofNat] using g.co.specialize (24:ℂ)
  have n26 : Reduces O 26 26 := by simpa only [map_ofNat] using g.co.specialize (26:ℂ)
  have n46 : Reduces O 46 46 := by simpa only [map_ofNat] using g.co.specialize (46:ℂ)
  have n56 : Reduces O 56 56 := by simpa only [map_ofNat] using g.co.specialize (56:ℂ)
  have v0 := (((((((((((((((((((((((((((((n8.mul h43).mul h53).mul h41).sub (((n8.mul h43).mul h53).mul h42)).sub ((n4.mul h43).mul h54)).add (((n18.mul h43).mul h52).mul (h41.pow 2))).sub ((((n24.mul h43).mul h52).mul h41).mul h42)).add (((n16.mul h43).mul h52).mul (h42.pow 2))).add ((n4.mul h44).mul h53)).sub (((n10.mul h44).mul h52).mul h41)).sub ((n8.mul (h53.pow 2)).mul h52)).add (((n6.mul h53).mul (h52.pow 2)).mul h41)).add (((n16.mul h53).mul (h52.pow 2)).mul h42)).add ((n24.mul h53).mul (h41.pow 3))).sub (((n46.mul h53).mul (h41.pow 2)).mul h42)).add (((n14.mul h53).mul h41).mul (h42.pow 2))).add ((n4.mul h45).mul h52)).sub ((n8.mul h54).mul (h52.pow 2))).sub ((n22.mul h54).mul (h41.pow 2))).add (((n26.mul h54).mul h41).mul h42)).sub ((n8.mul h54).mul (h42.pow 2))).add ((n4.mul h55).mul h41)).sub ((n4.mul h55).mul h42)).sub ((n6.mul (h52.pow 3)).mul (h41.pow 2))).sub (((n4.mul (h52.pow 3)).mul h41).mul h42)).add ((n56.mul h52).mul (h41.pow 4))).sub (((n16.mul h52).mul (h41.pow 3)).mul h42)).add (((n18.mul h52).mul (h41.pow 2)).mul (h42.pow 2))).sub (((n4.mul h52).mul h41).mul (h42.pow 3)))
  have hit := v0.unique u
  simp only [show ∀ d : ResidueField O, rf d 0 = 1 from fun _ => rfl,show ∀ d : ResidueField O, rf d 1 = (d+(0:ℕ))*rf d 0 from fun _ => rfl,show ∀ d : ResidueField O, rf d 2 = (d+(1:ℕ))*rf d 1 from fun _ => rfl,show ∀ d : ResidueField O, rf d 3 = (d+(2:ℕ))*rf d 2 from fun _ => rfl,show ∀ d : ResidueField O, rf d 4 = (d+(3:ℕ))*rf d 3 from fun _ => rfl,show ∀ d : ResidueField O, rf d 5 = (d+(4:ℕ))*rf d 4 from fun _ => rfl,show ∀ d : ResidueField O, rf d 6 = (d+(5:ℕ))*rf d 5 from fun _ => rfl,Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one] at hit
  linear_combination hit

end QSR.Integration.Ord.AxisField.Lower.ShearGc
