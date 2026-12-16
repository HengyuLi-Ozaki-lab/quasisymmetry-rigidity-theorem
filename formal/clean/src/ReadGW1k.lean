import CheckGW1k
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 1600000000
set_option maxRecDepth 250000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {η : K}

variable {x y z D : ResidueField O} {γ v : K}

theorem readVW1k (h : Ready u m) (r : Remaining) : read55 h r symV76 = V76 h := by
  change (k h)^2 * read55 h r s73 = V76 h
  rw [(readS74 h r).1];rfl

theorem gW1k (r : Remaining) (rows : FieldRows h r) (co : ConstantsIn O)
    (st : Reduces O (k h)⁻¹ 0) (se : Reduces O η 0)
    (lg : LogW1e h O η) (hw : W h∈O)
    (vz : Reduces O ((k h)⁻¹^2*η*V76 h) (-2))
    (vt : Reduces O ((k h)⁻¹^2*η*η*δ (V76 h)) (-2*y))
    (hx : Reduces O (η*X h) x) (hd : Reduces O (η^2*δ (X h)) D) :
    D=4*x^2-6*x*y+8*y^2 := by
  letI : CharZero (ResidueField O) := co.characteristic
  have l := lowW1k h r co st se (one_ne_zero : (1:K) ≠ 0)
    (by rw [div_one]; exact O.pow_mem (as_member st) 4) (by rw [div_one];exact as_member se)
    (slotsW1k h r co lg hw) 6 6 0 remGW1k certGW1k
  have gp : read55 h r pW1k = 0 := by
    change 2*(realInclusion m.a)^3*read55 h r originalP59 = 0
    have z : read55 h r originalP59 = 0 := rowP_zero h r rows
    rw [z,mul_zero]
  have gz : read55 h r originalG59 = 0 := by
    change read55 h r g57 / (3*(realInclusion m.a)^2*(k h)^8) = 0
    rw [g57_vanish h r rows,zero_div]
  change Reduces O (_ * (24*(realInclusion m.a)^5*read55 h r originalG59 -
    read55 h r lW1k * δ (read55 h r pW1k) - read55 h r jW1k * read55 h r pW1k -
    read55 h r mainGW1k)) 0 at l
  rw [gz,gp,map_zero,mul_zero,mul_zero,mul_zero,sub_zero,sub_zero,zero_sub,
    mul_neg,pow_zero,div_one] at l
  have lv := l.neg
  rw [neg_neg,neg_zero] at lv
  have rv := readVW1k h r
  have rx := (readS74 h r).2.1
  have a : Reduces O (24:K) 24 := by simpa only [map_ofNat] using co.specialize (24:ℂ)
  have b : Reduces O (8:K) 8 := by simpa only [map_ofNat] using co.specialize (8:ℂ)
  have c : Reduces O (6:K) 6 := by simpa only [map_ofNat] using co.specialize (6:ℂ)
  have d : Reduces O (4:K) 4 := by simpa only [map_ofNat] using co.specialize (4:ℂ)
  have pr := (a.mul (vz.pow 2)).mul ((((b.mul (vt.pow 2)).sub (((c.mul vt).mul vz).mul hx)).sub
    ((vz.pow 2).mul hd)).add ((d.mul (vz.pow 2)).mul (hx.pow 2)))
  have id : read55 h r mainGW1k =
      24*(k h)⁻¹^2*(V76 h)^2*(8*(δ (V76 h))^2-6*δ (V76 h)*V76 h*X h-
      V76 h^2*δ (X h)+4*V76 h^2*X h^2) := by
    rw [←rv,←rx];rfl
  rw [id] at lv
  have eq := pr.unique (by convert lv using 1;ring)
  linear_combination -eq/384

end QSR.Integration.Ord.AxisField.Lower
