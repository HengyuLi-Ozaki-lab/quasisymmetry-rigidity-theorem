import Packets0at
import Cells15V
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.Scale0at
open QSR.Target QSR.LocalJet Third IsLocalRing Fast PackT FaceZ Normal0as
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 240000000
set_option maxRecDepth 230000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K}
variable {κ f y π : ResidueField O}
variable {s : K} {σ : ℕ→K}

noncomputable def factors (n : ℕ) : Term55 :=
  let a := Term55.atom 2
  let b := Term55.atom 3
  let w := Term55.atom 41
  let k2 := Term55.pow (.atom 0) 2
  if n=1 then .div (.mul k2 w) (.mul (.lit 6) (.pow a 2))
  else if n=2 then .div (.mul k2 (.add (.mul a b) (.mul (.lit 2) (.pow w 2)))) (.mul (.lit 3) (.pow a 2))
  else if n=3 then .div (.mul k2 (.mul b w)) (.mul (.lit 2) a)
  else .div (.mul k2 (.mul (.lit 5) (.mul b (.add (.mul a b) (.pow w 2))))) (.mul (.lit 6) a)

noncomputable def rowJ : PackT.Data :=
  CellsV.snap13635.plus (((((runCode (factors 1)).mul (cacheV 1)).plus
    ((runCode (factors 2)).mul (cacheV 2))).plus (((runCode (factors 3)).mul (cacheV 3)).plus
      ((runCode (factors 4)).mul (cacheV 4)))).neg)

theorem rowJ_ok (r : Remaining) (rows : FieldRows h r) :
    PackT.Correct (symbolW0q h r) 0 rowJ := by
  have c := cached r rows 9
  have e : runCode (equationsT1 9) = CellsV.snap13635 := CellsV.valueX0V
  rw [← cacheV_correct,e] at c
  have t (n : ℕ) : PackT.Correct (symbolW0q h r) 0
      ((runCode (factors n)).mul (cacheV n)) := by
    have x := (runCode_spec h r (factors n)).mul (cached r rows n)
    rw [mul_zero] at x
    exact x
  have z := c.plus ((((t 1).plus (t 2)).plus ((t 3).plus (t 4))).neg)
  simp only [add_zero,neg_zero] at z
  exact z

end QSR.Integration.Ord.AxisField.Lower.Scale0at
