import Check100
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 10500000
set_option maxRecDepth 16000

variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable (h : Ready u m) (r : Remaining) {O : ValuationSubring K} {η : K}


theorem lower100 {A D T U V M : K}
    (na : A ≠ 0) (nd : D ≠ 0)
    (lo : Reduces O (A^6*(0-T-U*D-V*M)) 0)
    (lu : Reduces O (A^2*η*U) 0)
    (lv : Reduces O (A^2*V) 0)
    (bound : η/(A^4*D) ∈ O) (area : η*M/D ∈ O) :
    Reduces O (A^2*η*T/D) 0 := by
  have x := lo.mul (Reduces.self (⟨_,bound⟩:O))
  have y := lv.mul (Reduces.self (⟨_,area⟩:O))
  simp only [zero_mul] at x y
  have z := ((x.add lu).add y).neg
  rw [zero_add,zero_add,neg_zero] at z
  change Reduces O (-(A^6*(0-T-U*D-V*M)*(η/(A^4*D)) +
    A^2*η*U + A^2*V*(η*M/D))) 0 at z
  convert z using 1
  field_simp
  ring

theorem drive_small100 (rows : FieldRows h r) {w v b d : ResidueField O}
    (co : ConstantsIn O) (st : Reduces O (k h)⁻¹ 0)
    (g : Tangent69 h O η) (hw : Reduces O (W h) w) (hu : Reduces O (U h) v)
    (nx : X h ≠ 0) (sm : Reduces O (η / (k h)⁻¹^2) 0)
    (size : Size94 h r O η) {i : ℂ} (chart : Chart95 h r O co v η i b d) :
    Reduces O ((k h)⁻¹^2*η*read55 h r drive100/disc94 h r) 0 := by
  have mem := pairs97 h r chart true 0 1
  rw [show (0:ℕ)+1=1 from rfl,pow_one] at mem
  obtain ⟨_,_,nb,_,_,hb,_⟩ := chart
  have slots := slots81 h r co st g hw hu nx hb nb
  have lo := low81 h r co st sm slots 6 0 rem100 rem_test100
  have lu := low81 h r co st sm slots 2 1 outer100 outer_test100
  have lv := low81 h r co st sm slots 2 0 area100 area_test100
  rw [pow_one] at lu
  rw [pow_zero,mul_one] at lv lo
  change Reduces O ((k h)⁻¹^6*(read55 h r P81 - read55 h r drive100 -
    read55 h r outer100*disc94 h r - read55 h r area100*read55 h r (pair97 true 0 1))) 0 at lo
  rw [(rows84 h r rows).1] at lo
  exact lower100 (inv_ne_zero (inc_ne (curvature_nonzero h))) size.2.1 lo lu lv size.2.2.2 mem

theorem drift100 {q : ResidueField O}
    (small : Reduces O ((k h)⁻¹^2*η*read55 h r drive100/disc94 h r) 0)
    (shift : Reduces O (((k h)⁻¹^2*(2*left95 h/realInclusion m.a-W h))*
      (η*read55 h r (pair97 false 0 1)/disc94 h r)) q) :
    Reduces O ((k h)⁻¹^2*η*(δ (δ (disc94 h r))+
      (k h)^2*realInclusion m.a*δ (left95 h))/disc94 h r) q := by
  have left : read55 h r r81.1 = left95 h := (read_vec97 h r 0).1
  change Reduces O ((k h)⁻¹^2*η*(δ (δ (disc94 h r))+
    (k h)^2*realInclusion m.a*δ (read55 h r r81.1) -
    (2*read55 h r r81.1/realInclusion m.a-read55 h r W74) *
    read55 h r (pair97 false 0 1))/disc94 h r) 0 at small
  rw [left,(readS74 h r).2.2.1] at small
  have x := small.add shift
  rw [zero_add] at x
  convert x using 1
  ring

end QSR.Integration.Ord.AxisField.Lower
