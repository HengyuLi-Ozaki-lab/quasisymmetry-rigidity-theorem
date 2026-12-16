import Check92
import Read92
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

noncomputable def Z92 := beta83 h * (q68 h + W h ^ 2)

theorem rawZ92 : eps83 h ^ 1 * read55 h r zSlot92 = Z92 h := by
  change eps83 h ^ 1 * (k h ^ 2 * (q68 h + read55 h r W74 ^ 2)) = Z92 h
  rw [pow_one,(readS74 h r).2.2.1,Z92,beta83,inv_pow,div_inv_eq_mul,mul_assoc]

theorem constants92 (co : ConstantsIn O) {w : ResidueField O} (hw : Reduces O (W h) w)
    (sb : Reduces O (beta83 h) 0) :
    Reduces O (Z92 h) 0 ∧ ∃ R, Reduces O (read55 h r rSlot92) R := by
  have ca := co.specialize (m.a:ℂ)
  have cb := co.specialize (m.b:ℂ)
  have two : Reduces O (2:K) 2 := by simpa only [map_ofNat] using co.specialize (2:ℂ)
  have z := sb.mul ((ca.mul cb).add (hw.pow 2))
  rw [zero_mul] at z
  exact ⟨z,_,(ca.mul (co.specialize (m.lam:ℂ))).add (two.mul (co.specialize (r.p₂ 2:ℂ)))⟩

theorem transfer92H0 (co : ConstantsIn O) (st : Reduces O (k h)⁻¹ 0)
    (sb : Reduces O (beta83 h) 0) (nx : X h ≠ 0)
    (slots : Cap89 O (k h)⁻¹ (beta83 h) (symbol55 h r))
    (zero : read55 h r H81 = 0) :
    ∃ z : K, form92H0 1 (xJet89 h 1) (xJet89 h 2) (xJet89 h 3) (yJet89 h 1) (yJet89 h 2) (yJet89 h 3) (eps83 h) (realInclusion m.a) (W h) (Y90 h) (Z92 h) (read55 h r rSlot92) = eps83 h*z ∧ Reduces O z 0 := by
  have low := transfer89 h r co st sb slots zero support92H0
  refine ⟨_,?_,low⟩
  have av : read55 h r (.atom 2) = realInclusion m.a := rfl
  rw [← mul_assoc,← pow_succ',read92H0,← hom92H0,rawX91 h r nx,rawY91,rawZ92,slot_x89 h r nx (i:=1) (by decide),slot_x89 h r nx (i:=2) (by decide),slot_x89 h r nx (i:=3) (by decide),slot_y89 h r nx (i:=1) (by decide),slot_y89 h r nx (i:=2) (by decide),slot_y89 h r nx (i:=3) (by decide),
    (readS74 h r).2.2.1,av,pow_one,mul_one]

theorem transfer92H1 (co : ConstantsIn O) (st : Reduces O (k h)⁻¹ 0)
    (sb : Reduces O (beta83 h) 0) (nx : X h ≠ 0)
    (slots : Cap89 O (k h)⁻¹ (beta83 h) (symbol55 h r))
    (zero : read55 h r H81.der = 0) :
    ∃ z : K, form92H1 1 (xJet89 h 1) (xJet89 h 2) (xJet89 h 3) (xJet89 h 4) (yJet89 h 1) (yJet89 h 2) (yJet89 h 3) (yJet89 h 4) (eps83 h) (realInclusion m.a) (W h) (Y90 h) (Z92 h) (read55 h r rSlot92) = eps83 h*z ∧ Reduces O z 0 := by
  have low := transfer89 h r co st sb slots zero support92H1
  refine ⟨_,?_,low⟩
  have av : read55 h r (.atom 2) = realInclusion m.a := rfl
  rw [← mul_assoc,← pow_succ',read92H1,← hom92H1,rawX91 h r nx,rawY91,rawZ92,slot_x89 h r nx (i:=1) (by decide),slot_x89 h r nx (i:=2) (by decide),slot_x89 h r nx (i:=3) (by decide),slot_x89 h r nx (i:=4) (by decide),slot_y89 h r nx (i:=1) (by decide),slot_y89 h r nx (i:=2) (by decide),slot_y89 h r nx (i:=3) (by decide),slot_y89 h r nx (i:=4) (by decide),
    (readS74 h r).2.2.1,av,pow_one,mul_one]

theorem transfer92H2 (co : ConstantsIn O) (st : Reduces O (k h)⁻¹ 0)
    (sb : Reduces O (beta83 h) 0) (nx : X h ≠ 0)
    (slots : Cap89 O (k h)⁻¹ (beta83 h) (symbol55 h r))
    (zero : read55 h r H81.der.der = 0) :
    ∃ z : K, form92H2 1 (xJet89 h 1) (xJet89 h 2) (xJet89 h 3) (xJet89 h 4) (xJet89 h 5) (yJet89 h 1) (yJet89 h 2) (yJet89 h 3) (yJet89 h 4) (yJet89 h 5) (eps83 h) (realInclusion m.a) (W h) (Y90 h) (Z92 h) (read55 h r rSlot92) = eps83 h*z ∧ Reduces O z 0 := by
  have low := transfer89 h r co st sb slots zero support92H2
  refine ⟨_,?_,low⟩
  have av : read55 h r (.atom 2) = realInclusion m.a := rfl
  rw [← mul_assoc,← pow_succ',read92H2,← hom92H2,rawX91 h r nx,rawY91,rawZ92,slot_x89 h r nx (i:=1) (by decide),slot_x89 h r nx (i:=2) (by decide),slot_x89 h r nx (i:=3) (by decide),slot_x89 h r nx (i:=4) (by decide),slot_x89 h r nx (i:=5) (by decide),slot_y89 h r nx (i:=1) (by decide),slot_y89 h r nx (i:=2) (by decide),slot_y89 h r nx (i:=3) (by decide),slot_y89 h r nx (i:=4) (by decide),slot_y89 h r nx (i:=5) (by decide),
    (readS74 h r).2.2.1,av,pow_one,mul_one]

theorem transfer92H3 (co : ConstantsIn O) (st : Reduces O (k h)⁻¹ 0)
    (sb : Reduces O (beta83 h) 0) (nx : X h ≠ 0)
    (slots : Cap89 O (k h)⁻¹ (beta83 h) (symbol55 h r))
    (zero : read55 h r H81.der.der.der = 0) :
    ∃ z : K, form92H3 1 (xJet89 h 1) (xJet89 h 2) (xJet89 h 3) (xJet89 h 4) (xJet89 h 5) (xJet89 h 6) (yJet89 h 1) (yJet89 h 2) (yJet89 h 3) (yJet89 h 4) (yJet89 h 5) (yJet89 h 6) (eps83 h) (realInclusion m.a) (W h) (Y90 h) (Z92 h) (read55 h r rSlot92) = eps83 h*z ∧ Reduces O z 0 := by
  have low := transfer89 h r co st sb slots zero support92H3
  refine ⟨_,?_,low⟩
  have av : read55 h r (.atom 2) = realInclusion m.a := rfl
  rw [← mul_assoc,← pow_succ',read92H3,← hom92H3,rawX91 h r nx,rawY91,rawZ92,slot_x89 h r nx (i:=1) (by decide),slot_x89 h r nx (i:=2) (by decide),slot_x89 h r nx (i:=3) (by decide),slot_x89 h r nx (i:=4) (by decide),slot_x89 h r nx (i:=5) (by decide),slot_x89 h r nx (i:=6) (by decide),slot_y89 h r nx (i:=1) (by decide),slot_y89 h r nx (i:=2) (by decide),slot_y89 h r nx (i:=3) (by decide),slot_y89 h r nx (i:=4) (by decide),slot_y89 h r nx (i:=5) (by decide),slot_y89 h r nx (i:=6) (by decide),
    (readS74 h r).2.2.1,av,pow_one,mul_one]

end QSR.Integration.Ord.AxisField.Lower
