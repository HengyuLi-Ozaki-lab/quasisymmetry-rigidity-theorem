import Physical77
import Jets77
import Drift77
import Face77
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 6500000
set_option maxRecDepth 12000

variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable (h : Ready u m) (r : Remaining) {O : ValuationSubring K} {η : K}


theorem exclude77 (rows : FieldRows h r) {w v y : ResidueField O}
    (co : ConstantsIn O) (st : Reduces O (k h)⁻¹ 0)
    (g : Tangent69 h O η) (hw : Reduces O (W h) w) (hu : Reduces O (U h) v)
    (bd : η / (k h)⁻¹^2 ∈ O) (ny : y ≠ 0) (hy : Reduces O (η*δ (U h)) y)
    (sx : Reduces O ((k h)⁻¹^2*X h) 0) : False := by
  letI : CharZero (ResidueField O) := co.characteristic
  obtain ⟨b,hb⟩ := (show ∃ b, Reduces O (η / (k h)⁻¹^2) b from
    ⟨_,Reduces.self (⟨_,bd⟩ : O)⟩)
  have nk : k h ≠ 0 := inc_ne (curvature_nonzero h)
  have hx : Reduces O (η*X h) 0 := by
    have h₀ := hb.mul sx
    rwa [← mul_assoc,div_mul_cancel₀ _ (pow_ne_zero _ (inv_ne_zero nk)),mul_zero] at h₀
  obtain ⟨q,t,hs,ds,hp,hq,ht⟩ := jets77 h co st g hw hu hy
  have ha : Reduces O (realInclusion m.a) _ := co.specialize (m.a:ℂ)
  have na : putConstant co (m.a:ℂ) ≠ 0 :=
    (map_ne_zero _).mpr (Complex.ofReal_ne_zero.mpr m.a_ne)
  have np : -2*y ≠ 0 := mul_ne_zero (by norm_num) ny
  obtain ⟨p,d,u⟩ := face77 nk ha hb hs hp hq ht (physical77 h r rows co st g hw hu sx bd)
  exact elim77 na np p d u (drift77 h co g hs ds hp hq hx hb ha)

end QSR.Integration.Ord.AxisField.Lower
