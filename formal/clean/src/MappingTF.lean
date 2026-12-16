import FinalTE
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
namespace CommonTF
open FaceZ





open Time0s Time0t EndW0r CommonTB
variable {w x t : ℂ} {r : Remaining}


noncomputable def entry (j : ℕ) : Term55 :=
  if j=1 then .inv (.atom 0) else if j≤16 then .atom j else
  if j≤21 then .atom (j+24) else if j≤25 then .atom (j+30) else .lit 0

noncomputable def old (h : Ready u m) (r : Remaining) (j : ℕ) : K := readW0q h r (entry j)

noncomputable def flat (h : Ready u m) (r : Remaining) (E : K) (j : ℕ) : K :=
    if j=26 then E else old h r j

noncomputable def scale (j : ℕ) : Expr68 :=
    if j≤1 then .lit 0 else if j≤16 then .atom j else
    if j=17 then .mul (.atom 26) (.atom j) else
    if j≤21 then .mul (.pow (.atom 26) (j-17)) (.atom j) else
    if j≤25 then .mul (.pow (.atom 26) (j-21)) (.atom j) else
    if j=26 then .atom 26 else
    if j=27 then .mul (.atom 26) (.pow (.atom 0) 2) else
    if j=28 then .pow (.atom 1) 2 else .lit 0

noncomputable def initial (j : ℕ) : Expr68 := if j=26 then .lit 0 else .atom j

noncomputable def shifted (j : ℕ) : Expr68 :=
    if j=17 then .add (.lit 1) (.neg (.mul (.mul (.mul (.atom 29) (.atom 2)) (.atom 26)) (.atom 28))) else
    if j=22 then .add (.mul (.atom 29) (.add (.lit 1) (.neg (.atom 18))))
      (.mul (.atom 26) (.add (.atom 22) (.atom 30))) else
    if j=23 then .add (.mul (.atom 29) (.add (.neg (.lit 1)) (.neg (.atom 19))))
      (.mul (.atom 26) (.atom 23)) else
    if j=24 then .add (.mul (.atom 29) (.add (.lit 2) (.neg (.atom 20))))
      (.mul (.atom 26) (.atom 24)) else
    if j=25 then .add (.mul (.atom 29) (.add (.neg (.lit 6)) (.neg (.atom 21))))
      (.mul (.atom 26) (.atom 25)) else
    if 29≤j then .lit 0 else .atom j

noncomputable def scaleCheck (p q : Expr68) (n : ℕ) :=
  Pack.zeroCheck ((q.code (fun j => (scale j).code ref68)).plus
    (((ref68 26).power n).mul (p.code (fun j => (initial j).code ref68))).neg)

noncomputable def offsetCheck (q v z : Expr68) :=
  equal68 shifted q (.add (.mul (.atom 26) v)
    (.mul (.add (.pow (.atom 29) 2) (.lit 1)) z))

noncomputable def connects (p : Expr68) (v : PackT.Data) :=
    PackT.zeroCheck ((runCode (p.term entry)).plus v.neg)

noncomputable def liftH : PackT.Data :=
    (runCode (.mul (.lit 12) (.pow (.atom 2) 2))).mul (shiftedH 3)

theorem liftH_ok (r : Remaining) (rows : FieldRows h r) :
    PackT.Correct (symbolW0q h r) 0 liftH := by
  have z := (runCode_spec h r (.mul (.lit 12) (.pow (.atom 2) 2))).mul (correctShift r rows 3)
  rw [mul_zero] at z
  exact z

noncomputable def eps (h : Ready u m) (i : ℂ) := (tilt h i)⁻¹
noncomputable def normX (h : Ready u m) (E : K) (j : ℕ) := E^(j+1)*δ^[j] (X h)
noncomputable def normT (h : Ready u m) (i : ℂ) (j : ℕ) :=
  if j=0 then shift h i else if j=1 then eps h i*sh1 h i else
   if j=2 then eps h i^2*sh2 h i else eps h i^3*sh3 h i

noncomputable def inputs (h : Ready u m) (r : Remaining) (i : ℂ) (j : ℕ) : K :=
  let E := eps h i
  if j≤1 then 0 else if j≤16 then old h r j else if j=17 then 0 else
  if j≤21 then normX h E (j-18) else if j≤25 then normT h i (j-22) else
  if j=26 then E else if j=27 then E*k h^2 else if j=28 then (k h)⁻¹^2 else
  if j=29 then turn i else if j=30 then realInclusion m.lam/2 else 0

end CommonTF
end QSR.Integration.Ord.AxisField.Lower
