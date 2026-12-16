import FoldW0q
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 18000000
set_option maxRecDepth 16000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable (h : Ready u m) (r : Remaining)
namespace RewriteW0q

private theorem real_fixed (x : ℝ) : δ (realInclusion x) = 0 :=
  δ.map_algebraMap (x : ℂ)

private theorem const_slot (n : ℕ)
    (sel : (2 ≤ n ∧ n ≤ 16) ∨ (29 ≤ n ∧ n ≤ 33) ∨ (36 ≤ n ∧ n ≤ 40)) :
    δ (symbolW0q h r n) = 0 := by
  rcases sel with ⟨l,b⟩ | ⟨l,b⟩ | ⟨l,b⟩ <;>
    interval_cases n <;>
    simp (config := {decide := true}) only [symbolW0q, FourN.symbolW0n, symbol55, ↓reduceIte, real_fixed]

private theorem next_slot (n : ℕ) (sel : (42 ≤ n ∧ n ≤ 50) ∨ (52 ≤ n ∧ n ≤ 60)) :
    symbolW0q h r (n+1) = δ (symbolW0q h r n) := by
  rcases sel with ⟨l,b⟩ | ⟨l,b⟩
  · simp only [symbolW0q, if_neg (show ¬n < 41 by omega),
      if_neg (show ¬n+1 < 41 by omega), if_neg (show ¬n=41 by omega),
      if_neg (show ¬n+1=41 by omega), if_pos (show n < 52 by omega),
      if_pos (show n+1 < 52 by omega)]
    rw [show n+1-42 = n-42+1 by omega, Function.iterate_succ_apply']
  · simp only [symbolW0q, if_neg (show ¬n < 41 by omega),
      if_neg (show ¬n+1 < 41 by omega), if_neg (show ¬n=41 by omega),
      if_neg (show ¬n+1=41 by omega), if_neg (show ¬n < 52 by omega),
      if_neg (show ¬n+1 < 52 by omega), if_pos (show n < 62 by omega),
      if_pos (show n+1 < 62 by omega)]
    rw [show n+1-52 = n-52+1 by omega, Function.iterate_succ_apply']

theorem readNil : readW0q h r nil = 0 := Nat.cast_zero

theorem readShear : readW0q h r shearRate = δ (W h) := by
  let a := algebraMap ℂ K (m.a:ℂ)
  let b := algebraMap ℂ K (m.b:ℂ)
  let l := algebraMap ℂ K (m.lam:ℂ)
  change -(W h)^2-a*b+a*(l-((2:ℕ):K)*inc (torsion h))/(k h)^2-a^2/(k h)^4=_
  rw [Nat.cast_ofNat]
  have z : δ (W h) + a*b + (W h)^2 =
      a*l/(k h)^2 - a^2/(k h)^4 - 2*(a*inc (torsion h)/(k h)^2) := shear_law h
  simp only [div_eq_mul_inv] at z ⊢
  linear_combination -z

theorem dAtom_spec (n : ℕ) : readW0q h r (dAtom n) = δ (symbolW0q h r n) := by
  unfold dAtom
  split
  · subst n
    change k h * (δ (k h) / k h) = δ (k h)
    exact mul_div_cancel₀ _ (inc_ne (curvature_nonzero h))
  split
  · subst n; exact readShear h r
  split
  · next ok => exact next_slot h r n ok
  split
  · next ok => exact (readNil h r).trans (const_slot h r n ok).symm
  rfl

theorem copyAtom_spec (n : ℕ) :
    readW0q h r (copyAtom n) = FourN.symbolW0n h r n := by
  unfold copyAtom
  split
  · subst n
    change W h / algebraMap ℂ K (m.a:ℂ) = j h
    rw [shear]
    exact mul_div_cancel_left₀ _ ((map_ne_zero _).mpr (Complex.ofReal_ne_zero.mpr m.a_ne))
  split
  · next hn => exact symbolW0q_prior h r n hn
  next hn =>
    rw [readNil,FourN.symbolW0n]
    split_ifs <;> first | rfl | omega


end RewriteW0q
end QSR.Integration.Ord.AxisField.Lower
