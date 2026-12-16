import Check91
import Read91
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 6500000
set_option maxRecDepth 12000

set_option maxHeartbeats 60000000
set_option maxRecDepth 50000

variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable (h : Ready u m) (r : Remaining) {O : ValuationSubring K} {η σ : K}

theorem rawY91 : eps83 h ^ 1 * read55 h r ySlot91 = Y90 h := by
  change eps83 h ^ 1 * (k h ^ 2 * read55 h r s73) = Y90 h
  rw [pow_one,(readS74 h r).1,Y90,beta83,inv_pow,div_inv_eq_mul,mul_assoc]

theorem rawX91 (nx : X h ≠ 0) : eps83 h ^ 1 * read55 h r (hx89 0) = 1 := by
  rw [slot_x89 h r nx (i:=0) (by decide),xJet89,(normalized84 h nx).1,pow_zero,pow_zero,one_mul,one_mul]

theorem transfer91P0 (co : ConstantsIn O) (st : Reduces O (k h)⁻¹ 0)
    (sb : Reduces O (beta83 h) 0) (nx : X h ≠ 0)
    (slots : Cap89 O (k h)⁻¹ (beta83 h) (symbol55 h r))
    (zero : read55 h r P81 = 0) :
    ∃ z : K, form91P0 1 (xJet89 h 1) (xJet89 h 2) (yJet89 h 1) (yJet89 h 2) (eps83 h) (realInclusion m.a) (W h) (Y90 h) = eps83 h*z ∧ Reduces O z 0 := by
  have low := transfer89 h r co st sb slots zero support91P0
  refine ⟨_,?_,low⟩
  have av : read55 h r (.atom 2) = realInclusion m.a := rfl
  rw [← mul_assoc,← pow_succ',read91P0,← hom91P0,rawX91 h r nx,rawY91,slot_x89 h r nx (i:=1) (by decide),slot_x89 h r nx (i:=2) (by decide),slot_y89 h r nx (i:=1) (by decide),slot_y89 h r nx (i:=2) (by decide),
    (readS74 h r).2.2.1,av,pow_one,mul_one]

theorem transfer91P1 (co : ConstantsIn O) (st : Reduces O (k h)⁻¹ 0)
    (sb : Reduces O (beta83 h) 0) (nx : X h ≠ 0)
    (slots : Cap89 O (k h)⁻¹ (beta83 h) (symbol55 h r))
    (zero : read55 h r P81.der = 0) :
    ∃ z : K, form91P1 1 (xJet89 h 1) (xJet89 h 2) (xJet89 h 3) (yJet89 h 1) (yJet89 h 2) (yJet89 h 3) (eps83 h) (realInclusion m.a) (W h) (Y90 h) = eps83 h*z ∧ Reduces O z 0 := by
  have low := transfer89 h r co st sb slots zero support91P1
  refine ⟨_,?_,low⟩
  have av : read55 h r (.atom 2) = realInclusion m.a := rfl
  rw [← mul_assoc,← pow_succ',read91P1,← hom91P1,rawX91 h r nx,rawY91,slot_x89 h r nx (i:=1) (by decide),slot_x89 h r nx (i:=2) (by decide),slot_x89 h r nx (i:=3) (by decide),slot_y89 h r nx (i:=1) (by decide),slot_y89 h r nx (i:=2) (by decide),slot_y89 h r nx (i:=3) (by decide),
    (readS74 h r).2.2.1,av,pow_one,mul_one]

theorem transfer91P2 (co : ConstantsIn O) (st : Reduces O (k h)⁻¹ 0)
    (sb : Reduces O (beta83 h) 0) (nx : X h ≠ 0)
    (slots : Cap89 O (k h)⁻¹ (beta83 h) (symbol55 h r))
    (zero : read55 h r P81.der.der = 0) :
    ∃ z : K, form91P2 1 (xJet89 h 1) (xJet89 h 2) (xJet89 h 3) (xJet89 h 4) (yJet89 h 1) (yJet89 h 2) (yJet89 h 3) (yJet89 h 4) (eps83 h) (realInclusion m.a) (W h) (Y90 h) = eps83 h*z ∧ Reduces O z 0 := by
  have low := transfer89 h r co st sb slots zero support91P2
  refine ⟨_,?_,low⟩
  have av : read55 h r (.atom 2) = realInclusion m.a := rfl
  rw [← mul_assoc,← pow_succ',read91P2,← hom91P2,rawX91 h r nx,rawY91,slot_x89 h r nx (i:=1) (by decide),slot_x89 h r nx (i:=2) (by decide),slot_x89 h r nx (i:=3) (by decide),slot_x89 h r nx (i:=4) (by decide),slot_y89 h r nx (i:=1) (by decide),slot_y89 h r nx (i:=2) (by decide),slot_y89 h r nx (i:=3) (by decide),slot_y89 h r nx (i:=4) (by decide),
    (readS74 h r).2.2.1,av,pow_one,mul_one]

theorem transfer91P3 (co : ConstantsIn O) (st : Reduces O (k h)⁻¹ 0)
    (sb : Reduces O (beta83 h) 0) (nx : X h ≠ 0)
    (slots : Cap89 O (k h)⁻¹ (beta83 h) (symbol55 h r))
    (zero : read55 h r P81.der.der.der = 0) :
    ∃ z : K, form91P3 1 (xJet89 h 1) (xJet89 h 2) (xJet89 h 3) (xJet89 h 4) (xJet89 h 5) (yJet89 h 1) (yJet89 h 2) (yJet89 h 3) (yJet89 h 4) (yJet89 h 5) (eps83 h) (realInclusion m.a) (W h) (Y90 h) = eps83 h*z ∧ Reduces O z 0 := by
  have low := transfer89 h r co st sb slots zero support91P3
  refine ⟨_,?_,low⟩
  have av : read55 h r (.atom 2) = realInclusion m.a := rfl
  rw [← mul_assoc,← pow_succ',read91P3,← hom91P3,rawX91 h r nx,rawY91,slot_x89 h r nx (i:=1) (by decide),slot_x89 h r nx (i:=2) (by decide),slot_x89 h r nx (i:=3) (by decide),slot_x89 h r nx (i:=4) (by decide),slot_x89 h r nx (i:=5) (by decide),slot_y89 h r nx (i:=1) (by decide),slot_y89 h r nx (i:=2) (by decide),slot_y89 h r nx (i:=3) (by decide),slot_y89 h r nx (i:=4) (by decide),slot_y89 h r nx (i:=5) (by decide),
    (readS74 h r).2.2.1,av,pow_one,mul_one]

theorem transfer91P4 (co : ConstantsIn O) (st : Reduces O (k h)⁻¹ 0)
    (sb : Reduces O (beta83 h) 0) (nx : X h ≠ 0)
    (slots : Cap89 O (k h)⁻¹ (beta83 h) (symbol55 h r))
    (zero : read55 h r P81.der.der.der.der = 0) :
    ∃ z : K, form91P4 1 (xJet89 h 1) (xJet89 h 2) (xJet89 h 3) (xJet89 h 4) (xJet89 h 5) (xJet89 h 6) (yJet89 h 1) (yJet89 h 2) (yJet89 h 3) (yJet89 h 4) (yJet89 h 5) (yJet89 h 6) (eps83 h) (realInclusion m.a) (W h) (Y90 h) = eps83 h*z ∧ Reduces O z 0 := by
  have low := transfer89 h r co st sb slots zero support91P4
  refine ⟨_,?_,low⟩
  have av : read55 h r (.atom 2) = realInclusion m.a := rfl
  rw [← mul_assoc,← pow_succ',read91P4,← hom91P4,rawX91 h r nx,rawY91,slot_x89 h r nx (i:=1) (by decide),slot_x89 h r nx (i:=2) (by decide),slot_x89 h r nx (i:=3) (by decide),slot_x89 h r nx (i:=4) (by decide),slot_x89 h r nx (i:=5) (by decide),slot_x89 h r nx (i:=6) (by decide),slot_y89 h r nx (i:=1) (by decide),slot_y89 h r nx (i:=2) (by decide),slot_y89 h r nx (i:=3) (by decide),slot_y89 h r nx (i:=4) (by decide),slot_y89 h r nx (i:=5) (by decide),slot_y89 h r nx (i:=6) (by decide),
    (readS74 h r).2.2.1,av,pow_one,mul_one]

end QSR.Integration.Ord.AxisField.Lower
