import BasicTL
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast PackT
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 720000000
set_option maxRecDepth 200000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {e : K}
namespace CommonTL
open FaceZ





theorem not_both (q : ℚ) (p : ℕ) [NeZero p] [Fact (Nat.Prime p)]
    (sn : (q.num:ZMod p)=0) (sd : (q.den:ZMod p)=0) : False := by
  have c : IsCoprime q.num (q.den:ℤ) :=
    Int.isCoprime_iff_nat_coprime.mpr (by rw [Int.natAbs_natCast];exact q.reduced)
  obtain ⟨x,y,r⟩ := c
  have e := congrArg (fun z : ℤ => (z:ZMod p)) r
  dsimp only at e
  push_cast at e
  simp only [sn,sd,mul_zero,add_zero] at e
  exact zero_ne_one e

theorem root0 {F : Type} [Field F] [CharZero F] {d : F}
    (pd : PosIW1i d) : 8*d^2 - 11*d - 40≠0 := by
  obtain ⟨q,_,rfl⟩ := pd
  have den : (q.den:F)≠0 := Nat.cast_ne_zero.mpr q.den_nz
  letI : Fact (Nat.Prime 17) := ⟨by decide⟩
  have cap : ∀ v : ZMod 17, 8*v^2 - 11*v - 40≠0 := by decide +kernel
  intro z
  have g : 8*q.num^2 - 11*q.num*(q.den:ℤ) - 40*(q.den:ℤ)^2 = 0 := by
    apply (show Function.Injective (fun z : ℤ => (z:F)) from Int.cast_injective)
    dsimp only
    push_cast
    rw [Rat.cast_def] at z
    linear_combination (norm := field_simp <;> ring) (q.den:F)^2*z
  have r := congrArg (fun z : ℤ => (z:ZMod 17)) g
  dsimp only at r
  push_cast at r
  by_cases h : (q.den:ZMod 17)=0
  · simp only [h,zero_mul,mul_zero,sub_zero,add_zero,zero_pow (by decide : 2≠0),
      zero_pow (by decide : 3≠0)] at r
    have f : (q.num:ZMod 17)=0 :=
      by
        by_contra nn
        exact mul_ne_zero (by decide +kernel : (8:ZMod 17)≠0) (pow_ne_zero 2 nn) r
    exact not_both q 17 f h
  apply cap ((q.num:ZMod 17)/q.den)
  linear_combination (norm := field_simp <;> ring) r/(q.den:ZMod 17)^2

theorem root1 {F : Type} [Field F] [CharZero F] {d : F}
    (pd : PosIW1i d) : 8*d^2 - 59*d + 65≠0 := by
  obtain ⟨q,_,rfl⟩ := pd
  have den : (q.den:F)≠0 := Nat.cast_ne_zero.mpr q.den_nz
  letI : Fact (Nat.Prime 17) := ⟨by decide⟩
  have cap : ∀ v : ZMod 17, 8*v^2 - 59*v + 65≠0 := by decide +kernel
  intro z
  have g : 8*q.num^2 - 59*q.num*(q.den:ℤ) + 65*(q.den:ℤ)^2 = 0 := by
    apply (show Function.Injective (fun z : ℤ => (z:F)) from Int.cast_injective)
    dsimp only
    push_cast
    rw [Rat.cast_def] at z
    linear_combination (norm := field_simp <;> ring) (q.den:F)^2*z
  have r := congrArg (fun z : ℤ => (z:ZMod 17)) g
  dsimp only at r
  push_cast at r
  by_cases h : (q.den:ZMod 17)=0
  · simp only [h,zero_mul,mul_zero,sub_zero,add_zero,zero_pow (by decide : 2≠0),
      zero_pow (by decide : 3≠0)] at r
    have f : (q.num:ZMod 17)=0 :=
      by
        by_contra nn
        exact mul_ne_zero (by decide +kernel : (8:ZMod 17)≠0) (pow_ne_zero 2 nn) r
    exact not_both q 17 f h
  apply cap ((q.num:ZMod 17)/q.den)
  linear_combination (norm := field_simp <;> ring) r/(q.den:ZMod 17)^2

theorem root2 {F : Type} [Field F] [CharZero F] {d : F}
    (pd : PosIW1i d) : 40*d^2 - 683*d - 200≠0 := by
  obtain ⟨q,_,rfl⟩ := pd
  have den : (q.den:F)≠0 := Nat.cast_ne_zero.mpr q.den_nz
  letI : Fact (Nat.Prime 7) := ⟨by decide⟩
  have cap : ∀ v : ZMod 7, 40*v^2 - 683*v - 200≠0 := by decide +kernel
  intro z
  have g : 40*q.num^2 - 683*q.num*(q.den:ℤ) - 200*(q.den:ℤ)^2 = 0 := by
    apply (show Function.Injective (fun z : ℤ => (z:F)) from Int.cast_injective)
    dsimp only
    push_cast
    rw [Rat.cast_def] at z
    linear_combination (norm := field_simp <;> ring) (q.den:F)^2*z
  have r := congrArg (fun z : ℤ => (z:ZMod 7)) g
  dsimp only at r
  push_cast at r
  by_cases h : (q.den:ZMod 7)=0
  · simp only [h,zero_mul,mul_zero,sub_zero,add_zero,zero_pow (by decide : 2≠0),
      zero_pow (by decide : 3≠0)] at r
    have f : (q.num:ZMod 7)=0 :=
      by
        by_contra nn
        exact mul_ne_zero (by decide +kernel : (40:ZMod 7)≠0) (pow_ne_zero 2 nn) r
    exact not_both q 7 f h
  apply cap ((q.num:ZMod 7)/q.den)
  linear_combination (norm := field_simp <;> ring) r/(q.den:ZMod 7)^2

theorem root3 {F : Type} [Field F] [CharZero F] {d : F}
    (pd : PosIW1i d) : 40*d^2 - 1243*d + 5529≠0 := by
  obtain ⟨q,_,rfl⟩ := pd
  have den : (q.den:F)≠0 := Nat.cast_ne_zero.mpr q.den_nz
  letI : Fact (Nat.Prime 11) := ⟨by decide⟩
  have cap : ∀ v : ZMod 11, 40*v^2 - 1243*v + 5529≠0 := by decide +kernel
  intro z
  have g : 40*q.num^2 - 1243*q.num*(q.den:ℤ) + 5529*(q.den:ℤ)^2 = 0 := by
    apply (show Function.Injective (fun z : ℤ => (z:F)) from Int.cast_injective)
    dsimp only
    push_cast
    rw [Rat.cast_def] at z
    linear_combination (norm := field_simp <;> ring) (q.den:F)^2*z
  have r := congrArg (fun z : ℤ => (z:ZMod 11)) g
  dsimp only at r
  push_cast at r
  by_cases h : (q.den:ZMod 11)=0
  · simp only [h,zero_mul,mul_zero,sub_zero,add_zero,zero_pow (by decide : 2≠0),
      zero_pow (by decide : 3≠0)] at r
    have f : (q.num:ZMod 11)=0 :=
      by
        by_contra nn
        exact mul_ne_zero (by decide +kernel : (40:ZMod 11)≠0) (pow_ne_zero 2 nn) r
    exact not_both q 11 f h
  apply cap ((q.num:ZMod 11)/q.den)
  linear_combination (norm := field_simp <;> ring) r/(q.den:ZMod 11)^2

theorem root4 {F : Type} [Field F] [CharZero F] {d : F}
    (pd : PosIW1i d) : 143492*d^3 - 2805516*d^2 + 16999595*d - 32205205≠0 := by
  obtain ⟨q,_,rfl⟩ := pd
  have den : (q.den:F)≠0 := Nat.cast_ne_zero.mpr q.den_nz
  letI : Fact (Nat.Prime 31) := ⟨by decide⟩
  have cap : ∀ v : ZMod 31, 143492*v^3 - 2805516*v^2 + 16999595*v - 32205205≠0 := by decide +kernel
  intro z
  have g : 143492*q.num^3 - 2805516*q.num^2*(q.den:ℤ) + 16999595*q.num*(q.den:ℤ)^2 - 32205205*(q.den:ℤ)^3 = 0 := by
    apply (show Function.Injective (fun z : ℤ => (z:F)) from Int.cast_injective)
    dsimp only
    push_cast
    rw [Rat.cast_def] at z
    linear_combination (norm := field_simp <;> ring) (q.den:F)^3*z
  have r := congrArg (fun z : ℤ => (z:ZMod 31)) g
  dsimp only at r
  push_cast at r
  by_cases h : (q.den:ZMod 31)=0
  · simp only [h,zero_mul,mul_zero,sub_zero,add_zero,zero_pow (by decide : 2≠0),
      zero_pow (by decide : 3≠0)] at r
    have f : (q.num:ZMod 31)=0 :=
      by
        by_contra nn
        exact mul_ne_zero (by decide +kernel : (143492:ZMod 31)≠0) (pow_ne_zero 3 nn) r
    exact not_both q 31 f h
  apply cap ((q.num:ZMod 31)/q.den)
  linear_combination (norm := field_simp <;> ring) r/(q.den:ZMod 31)^3

end CommonTL
end QSR.Integration.Ord.AxisField.Lower
