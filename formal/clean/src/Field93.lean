import Read93
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 6500000
set_option maxRecDepth 12000

set_option maxHeartbeats 250000000
set_option maxRecDepth 50000

variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable (h : Ready u m) (r : Remaining) {O : ValuationSubring K} {η σ : K}

theorem constants93 (co : ConstantsIn O) {w : ResidueField O} (hw : Reduces O (W h) w)
    (sb : Reduces O (beta83 h) 0) :
    Reduces O (eps83 h ^ 1 * read55 h r zSlot93) 0 ∧
    Reduces O (eps83 h ^ 1 * read55 h r rSlot93) 0 ∧
    Reduces O (eps83 h ^ 1 * read55 h r dSlot93) 0 := by
  have ca := co.specialize (m.a:ℂ)
  have cb := co.specialize (m.b:ℂ)
  have cl := co.specialize (m.lam:ℂ)
  have c7 := co.specialize (r.p₂ 1:ℂ)
  have c8 := co.specialize (r.p₂ 2:ℂ)
  have two : Reduces O (2:K) 2 := by simpa only [map_ofNat] using co.specialize (2:ℂ)
  have a : putConstant co (m.a:ℂ) ≠ 0 := (map_ne_zero _).mpr (Complex.ofReal_ne_zero.mpr m.a_ne)
  rw [shear h] at hw
  have cj := hw.div ca a
  have av : realInclusion m.a ≠ 0 := (map_ne_zero (algebraMap ℂ K)).mpr (Complex.ofReal_ne_zero.mpr m.a_ne)
  change Reduces O ((realInclusion m.a*Third.j h)/realInclusion m.a) _ at cj
  rw [mul_div_cancel_left₀ _ av] at cj
  have z := sb.mul ((ca.mul cb).sub (two.mul (hw.pow 2)))
  have R := sb.mul (c7.sub ((two.mul c8).mul cj))
  have D := sb.mul (cl.mul hw)
  rw [zero_mul,beta83,inv_pow,div_inv_eq_mul,mul_assoc] at z R D
  simp only [pow_one]
  exact ⟨z,R,D⟩

theorem transfer93G0 (support93G0 : check89 5 (runCode (rem89 4 24 G81 face93G0)) = true) (co : ConstantsIn O) (st : Reduces O (k h)⁻¹ 0)
    (sb : Reduces O (beta83 h) 0) (nx : X h ≠ 0)
    (slots : Cap89 O (k h)⁻¹ (beta83 h) (symbol55 h r))
    (zero : read55 h r G81 = 0) :
    ∃ z : K, form93G0 1 (xJet89 h 1) (xJet89 h 2) (xJet89 h 3) (yJet89 h 1) (yJet89 h 2) (yJet89 h 3) (eps83 h) (realInclusion m.a) (W h) (Y90 h) (eps83 h ^ 1 * read55 h r zSlot93) (eps83 h ^ 1 * read55 h r rSlot93) (eps83 h ^ 1 * read55 h r dSlot93) (read55 h r (.atom 4)) = eps83 h*z ∧ Reduces O z 0 := by
  have low := transfer89 h r co st sb slots zero support93G0
  refine ⟨_,?_,low⟩
  have av : read55 h r (.atom 2) = realInclusion m.a := rfl
  rw [← mul_assoc,← pow_succ',read93G0,← hom93G0,rawX91 h r nx,rawY91,slot_x89 h r nx (i:=1) (by decide),slot_x89 h r nx (i:=2) (by decide),slot_x89 h r nx (i:=3) (by decide),slot_y89 h r nx (i:=1) (by decide),slot_y89 h r nx (i:=2) (by decide),slot_y89 h r nx (i:=3) (by decide),
    (readS74 h r).2.2.1,av,mul_one,pow_one]

theorem transfer93G1 (support93G1 : check89 6 (runCode (rem89 5 48 G81.der face93G1)) = true) (co : ConstantsIn O) (st : Reduces O (k h)⁻¹ 0)
    (sb : Reduces O (beta83 h) 0) (nx : X h ≠ 0)
    (slots : Cap89 O (k h)⁻¹ (beta83 h) (symbol55 h r))
    (zero : read55 h r G81.der = 0) :
    ∃ z : K, form93G1 1 (xJet89 h 1) (xJet89 h 2) (xJet89 h 3) (xJet89 h 4) (yJet89 h 1) (yJet89 h 2) (yJet89 h 3) (yJet89 h 4) (eps83 h) (realInclusion m.a) (W h) (Y90 h) (eps83 h ^ 1 * read55 h r zSlot93) (eps83 h ^ 1 * read55 h r rSlot93) (eps83 h ^ 1 * read55 h r dSlot93) (read55 h r (.atom 4)) = eps83 h*z ∧ Reduces O z 0 := by
  have low := transfer89 h r co st sb slots zero support93G1
  refine ⟨_,?_,low⟩
  have av : read55 h r (.atom 2) = realInclusion m.a := rfl
  rw [← mul_assoc,← pow_succ',read93G1,← hom93G1,rawX91 h r nx,rawY91,slot_x89 h r nx (i:=1) (by decide),slot_x89 h r nx (i:=2) (by decide),slot_x89 h r nx (i:=3) (by decide),slot_x89 h r nx (i:=4) (by decide),slot_y89 h r nx (i:=1) (by decide),slot_y89 h r nx (i:=2) (by decide),slot_y89 h r nx (i:=3) (by decide),slot_y89 h r nx (i:=4) (by decide),
    (readS74 h r).2.2.1,av,mul_one,pow_one]

theorem transfer93G2 (support93G2 : check89 7 (runCode (rem89 6 24 G81.der.der face93G2)) = true) (co : ConstantsIn O) (st : Reduces O (k h)⁻¹ 0)
    (sb : Reduces O (beta83 h) 0) (nx : X h ≠ 0)
    (slots : Cap89 O (k h)⁻¹ (beta83 h) (symbol55 h r))
    (zero : read55 h r G81.der.der = 0) :
    ∃ z : K, form93G2 1 (xJet89 h 1) (xJet89 h 2) (xJet89 h 3) (xJet89 h 4) (xJet89 h 5) (yJet89 h 1) (yJet89 h 2) (yJet89 h 3) (yJet89 h 4) (yJet89 h 5) (eps83 h) (realInclusion m.a) (W h) (Y90 h) (eps83 h ^ 1 * read55 h r zSlot93) (eps83 h ^ 1 * read55 h r rSlot93) (eps83 h ^ 1 * read55 h r dSlot93) (read55 h r (.atom 8)) (read55 h r (.atom 4)) = eps83 h*z ∧ Reduces O z 0 := by
  have low := transfer89 h r co st sb slots zero support93G2
  refine ⟨_,?_,low⟩
  have av : read55 h r (.atom 2) = realInclusion m.a := rfl
  rw [← mul_assoc,← pow_succ',read93G2,← hom93G2,rawX91 h r nx,rawY91,slot_x89 h r nx (i:=1) (by decide),slot_x89 h r nx (i:=2) (by decide),slot_x89 h r nx (i:=3) (by decide),slot_x89 h r nx (i:=4) (by decide),slot_x89 h r nx (i:=5) (by decide),slot_y89 h r nx (i:=1) (by decide),slot_y89 h r nx (i:=2) (by decide),slot_y89 h r nx (i:=3) (by decide),slot_y89 h r nx (i:=4) (by decide),slot_y89 h r nx (i:=5) (by decide),
    (readS74 h r).2.2.1,av,mul_one,pow_one]

theorem transfer93G3 (support93G3 : check89 8 (runCode (rem89 7 48 G81.der.der.der face93G3)) = true) (co : ConstantsIn O) (st : Reduces O (k h)⁻¹ 0)
    (sb : Reduces O (beta83 h) 0) (nx : X h ≠ 0)
    (slots : Cap89 O (k h)⁻¹ (beta83 h) (symbol55 h r))
    (zero : read55 h r G81.der.der.der = 0) :
    ∃ z : K, form93G3 1 (xJet89 h 1) (xJet89 h 2) (xJet89 h 3) (xJet89 h 4) (xJet89 h 5) (xJet89 h 6) (yJet89 h 1) (yJet89 h 2) (yJet89 h 3) (yJet89 h 4) (yJet89 h 5) (yJet89 h 6) (eps83 h) (realInclusion m.a) (W h) (Y90 h) (eps83 h ^ 1 * read55 h r zSlot93) (eps83 h ^ 1 * read55 h r rSlot93) (eps83 h ^ 1 * read55 h r dSlot93) (read55 h r (.atom 8)) (read55 h r (.atom 4)) = eps83 h*z ∧ Reduces O z 0 := by
  have low := transfer89 h r co st sb slots zero support93G3
  refine ⟨_,?_,low⟩
  have av : read55 h r (.atom 2) = realInclusion m.a := rfl
  rw [← mul_assoc,← pow_succ',read93G3,← hom93G3,rawX91 h r nx,rawY91,slot_x89 h r nx (i:=1) (by decide),slot_x89 h r nx (i:=2) (by decide),slot_x89 h r nx (i:=3) (by decide),slot_x89 h r nx (i:=4) (by decide),slot_x89 h r nx (i:=5) (by decide),slot_x89 h r nx (i:=6) (by decide),slot_y89 h r nx (i:=1) (by decide),slot_y89 h r nx (i:=2) (by decide),slot_y89 h r nx (i:=3) (by decide),slot_y89 h r nx (i:=4) (by decide),slot_y89 h r nx (i:=5) (by decide),slot_y89 h r nx (i:=6) (by decide),
    (readS74 h r).2.2.1,av,mul_one,pow_one]

end QSR.Integration.Ord.AxisField.Lower
