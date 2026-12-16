import Inputs56
noncomputable section
namespace QSR.Integration.Ord.AxisField.Fast
open QSR.Target QSR.LocalJet Third IsLocalRing Lower Lower.Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 3000000
set_option maxRecDepth 9000
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable (h : Ready u m) (r : Remaining)

variable {O : ValuationSubring K} (p : FirstCenter h O)
    (c : FastChart O (fastU h) (fastV h))
    (d : JerkChart O ((c.e:K)^2*fastT h))

include p

theorem fourth_sized {I A B' : ResidueField O}
    (hi : Reduces O (scaledJet h c.e d.w 3 (k h)) I)
    (ha : Reduces O (scaledJet h c.e d.w 4 (k h)) A)
    (hb : Reduces O (scaledJet h c.e d.w 4 (j h)) B') :
    Sized56 O ((δ (k h))⁻¹) c.e d.w (symbol55 h r) 4 5 := by
  intro i ii ci
  by_cases v : i = 20
  · subst i; exact as_member ha
  by_cases t : i = 26
  · subst i; exact as_member hb
  have eq : order56 4 i = order56 3 i ∧ order56 3 i ≤ 4 := by
    unfold order56 at *
    split_ifs at * <;> omega
  unfold extra56 level56
  rw [eq.1]
  exact first_sized h r p c d hi i ii eq.2

theorem fourth_small {I A B' : ResidueField O}
    (hi : Reduces O (scaledJet h c.e d.w 3 (k h)) I)
    (ha : Reduces O (scaledJet h c.e d.w 4 (k h)) A)
    (hb : Reduces O (scaledJet h c.e d.w 4 (j h)) B')
    (x : Term55) (test : small56 4 5 4 2 (runCode x) = true) :
    Reduces O (((δ (k h))⁻¹)^6 * (c.e:K)^4 * (d.w:K)^2 * read55 h r x) 0 := by
  have u : Reduces O (Pack.basis (symbol55 h r)) (1*putConstant p.base (m.a:ℂ)) :=
    p.curv.mul (p.base.specialize (m.a:ℂ))
  have nz : 1*putConstant p.base (m.a:ℂ) ≠ 0 :=
    mul_ne_zero one_ne_zero ((map_ne_zero _).mpr (Complex.ofReal_ne_zero.mpr m.a_ne))
  exact check_small p.base p.small (fourth_sized h r p c d hi ha hb) u nz (runCode_spec h r x) test

end QSR.Integration.Ord.AxisField.Fast
