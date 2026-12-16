import LowW4o
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack Transport4c
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 1600000000
set_option maxRecDepth 230000
namespace Face4o
open Drift4d Spectrum4j
open Face4m (raw Fil Marks enough outside localTag permitted before afterMap)
open Face4h (b e used chart cube useForm check3 candidate shift mdq mdj alpha beta m0 m1 m2 chartE)

variable {O : ValuationSubring K} {M : IntermediateField ℂ K} {R : Subring K}
variable {σ τ : ℕ → K} {r s A d E x y z : K} {i j k l : ℕ}

abbrev Five := ℕ → Form65
noncomputable def ad : Form65 := .mul (.atom 9) (.atom 10)
noncomputable def vv : Form65 := .atom 13
noncomputable def scaleIn (j : ℕ) : Form65 :=
  if j=12 ∨ j=14 ∨ j=15 then .mul ad (.atom j) else .atom j
noncomputable def polynomial (f : Five) : Form65 :=
  .add (f 0) (.mul vv (.add (f 1) (.mul vv (.add (f 2)
    (.mul vv (.add (f 3) (.mul vv (f 4))))))))
noncomputable def pack5 (f g h j k : Form65) : Five :=
  fun i => if i=0 then f else if i=1 then g else if i=2 then h else if i=3 then j else k
noncomputable def convolution (a c : Five) : Five :=
  pack5
    (.mul (a 0) (c 0))
    (.add (.mul (a 0) (c 1)) (.mul (a 1) (c 0)))
    (.add (.mul (a 0) (c 2)) (.add (.mul (a 1) (c 1)) (.mul (a 2) (c 0))))
    (.add (.mul (a 0) (c 3)) (.add (.mul (a 1) (c 2)) (.add (.mul (a 2) (c 1)) (.mul (a 3) (c 0)))))
    (.add (.mul (a 0) (c 4)) (.add (.mul (a 1) (c 3)) (.add (.mul (a 2) (c 2)) (.add (.mul (a 3) (c 1)) (.mul (a 4) (c 0))))))
noncomputable def byTerm (a c d₀ h : Five) : Five :=
  fun i => sub (sub (sub (a i) (c i)) (d₀ i)) (h i)
noncomputable def atDegree (p v r₀ : Five) (i : ℕ) : Form65 :=
  sub (p i) (.add (v i) (.mul ad (r₀ i)))
noncomputable def testRow (input out small hi w v : Form65) : Form65 :=
  sub (useForm scaleIn input)
    (.mul w (.add (.mul v out) (.add (.mul ad small) (.mul (fp133 vv 5) hi))))
noncomputable def normalized (σ : ℕ → K) (j : ℕ) :=
  if j=12 ∨ j=14 ∨ j=15 then chart σ j/(σ 9*σ 10) else chart σ j

noncomputable def Err (R : Subring K) (T E x : K) := ∃ u∈R, ∃ v∈R, x=T*u+E^6*v

end Face4o
end QSR.Integration.Ord.AxisField.Lower
