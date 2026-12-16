import WaitRGc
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

theorem waitR_scale {F : Type} [Field F] (e s t χ τ u41 u42 u43 u44 : F)
    (ns : s≠0) (nt : t≠0) (eq : e=s*t)
    (ex : χ=t⁻¹) (et : τ=1) :
    s^3*t^2*(((((-4)*u43)*(u41^2))-((8*u44)*u41))+((32*(u41^3))*u42))=(((((-4)*(χ*e^1*u43))*((e*u41)^2))-((8*(χ*e^2*u44))*(e*u41)))+((32*((e*u41)^3))*(χ*e^0*u42))) := by
  rw [eq,ex]
  field_simp
  ring

theorem waitR_value (r : Remaining) (rows : FieldRows h r)
    (g : Chart h O e κ) (f : Frame O s t (0,0) (-1,0) (symbolW0q h r))
    (eq : e=s*t) {v x : ResidueField O}
    (xx : ReadAt h O e (t⁻¹) (X h) v x)
    : 4*x*(2*v^2+v-8)=0 := by
  letI : CharZero (ResidueField O) := g.co.characteristic
  have u := waitR_face r rows f
  rw [waitR_read,waitR_scale e s t (t⁻¹) (1) (W h) (δ^[0] (X h)) (δ^[1] (X h)) (δ^[2] (X h)) f.ns f.nt eq rfl rfl] at u
  have h41 := g.hw
  have h42 := (xx.run g 0).value
  have h43 := (xx.run g 1).value
  have h44 := (xx.run g 2).value
  have n4 : Reduces O 4 4 := by simpa only [map_ofNat] using g.co.specialize (4:ℂ)
  have n8 : Reduces O 8 8 := by simpa only [map_ofNat] using g.co.specialize (8:ℂ)
  have n32 : Reduces O 32 32 := by simpa only [map_ofNat] using g.co.specialize (32:ℂ)
  have v0 := (((((n4.neg).mul h43).mul (h41.pow 2)).sub ((n8.mul h44).mul h41)).add ((n32.mul (h41.pow 3)).mul h42))
  have hit := v0.unique u
  simp only [show ∀ d : ResidueField O, rf d 0 = 1 from fun _ => rfl,show ∀ d : ResidueField O, rf d 1 = (d+(0:ℕ))*rf d 0 from fun _ => rfl,show ∀ d : ResidueField O, rf d 2 = (d+(1:ℕ))*rf d 1 from fun _ => rfl,show ∀ d : ResidueField O, rf d 3 = (d+(2:ℕ))*rf d 2 from fun _ => rfl,show ∀ d : ResidueField O, rf d 4 = (d+(3:ℕ))*rf d 3 from fun _ => rfl,show ∀ d : ResidueField O, rf d 5 = (d+(4:ℕ))*rf d 4 from fun _ => rfl,show ∀ d : ResidueField O, rf d 6 = (d+(5:ℕ))*rf d 5 from fun _ => rfl,Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one] at hit
  linear_combination hit

end QSR.Integration.Ord.AxisField.Lower.ShearGc
