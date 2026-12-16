import PhysZ
import ReductionV
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast PackT
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 18000000
set_option maxRecDepth 35000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {e : K}
namespace FaceZ


def baseR := (PackT.Data.atom 2).mul (cacheV 4)

def rawH : PackT.Data :=
  let k2 : Term55 := .div (.pow (.atom 0) 2) (.lit 6)
  let w : Term55 := .atom 41
  let l : Term55 := .mul (.lit 5) (.add (.mul (.atom 2) (.atom 3)) (.pow w 2))
  (cacheV 6).plus ((runCode k2).mul
    ((cacheV 2).neg.plus (((runCode w).mul (cacheV 3)).plus ((runCode l).mul (cacheV 4)))))

theorem cached (r : Remaining) (rows : FieldRows h r) (i : ℕ) :
    PackT.Correct (symbolW0q h r) 0 (cacheV i) := by
  have c := runCode_spec h r (equationsT1 i)
  rw [vanishedT1 r rows,cacheV_correct] at c
  exact c

theorem correctR (r : Remaining) (rows : FieldRows h r) :
    PackT.Correct (symbolW0q h r) 0 baseR := by
  have c := (PackT.Correct.atom (symbolW0q h r) 2).mul (cached r rows 4)
  rw [mul_zero] at c
  exact c

theorem correctH (r : Remaining) (rows : FieldRows h r) :
    PackT.Correct (symbolW0q h r) 0 rawH := by
  let k2 : Term55 := .div (.pow (.atom 0) 2) (.lit 6)
  let w : Term55 := .atom 41
  let l : Term55 := .mul (.lit 5) (.add (.mul (.atom 2) (.atom 3)) (.pow w 2))
  have c := (cached r rows 6).plus ((runCode_spec h r k2).mul
    ((cached r rows 2).neg.plus (((runCode_spec h r w).mul (cached r rows 3)).plus
      ((runCode_spec h r l).mul (cached r rows 4)))))
  simp only [neg_zero,mul_zero,add_zero] at c
  exact c

def shiftedH (n : ℕ) : PackT.Data :=
  rawH.plus (((PackT.Data.lit n).mul (.atom 52)).mul baseR).neg

theorem correctShift (r : Remaining) (rows : FieldRows h r) (n : ℕ) :
    PackT.Correct (symbolW0q h r) 0 (shiftedH n) := by
  have c := (correctH r rows).plus ((((PackT.Correct.lit (symbolW0q h r) n).mul
    (PackT.Correct.atom _ 52)).mul (correctR r rows)).neg)
  simp only [neg_zero,mul_zero,add_zero] at c
  exact c

def lowerR : PackT.Data := ((PackT.Data.lit 2).mul (.atom 2)).mul baseR
theorem correctLower (r : Remaining) (rows : FieldRows h r) :
    PackT.Correct (symbolW0q h r) 0 lowerR := by
  have c := ((PackT.Correct.lit (symbolW0q h r) 2).mul (PackT.Correct.atom _ 2)).mul (correctR r rows)
  rw [mul_zero] at c
  exact c

theorem transfer (r : Remaining) {s t : K} {q : ℕ} {p : PackT.Data}
    (g : Box O s t q (symbolW0q h r))
    (val : PackT.Correct (symbolW0q h r) 0 p) (a b : ℕ) (f : Term55)
    (chk : test q a b ((runCode f).plus p.neg)=true) :
    Reduces O (s^a*t^b*readW0q h r f) 0 := by
  have c := (runCode_spec h r f).plus val.neg
  rw [neg_zero,add_zero] at c
  exact g.transfer c chk


end FaceZ
end QSR.Integration.Ord.AxisField.Lower
