import Rest0af
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.Small0af
open QSR.Target QSR.LocalJet Third IsLocalRing Fast PackT FaceZ Triple0ac ShearGd
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 240000000
set_option maxRecDepth 180000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K}
variable {s t z e i : K} {ν : ℚ} {ι : ResidueField O}
noncomputable def mainLiftRe : Term55 := (.lit 0)
noncomputable def mainLiftIm : Term55 := (.sub (.add (.sub (.sub (.add (.add (.sub (.add (.sub (.add (.sub (.mul (.mul (.mul (.mul (.neg (.lit 32)) (.atom 2)) (.atom 43)) (.atom 53)) (.pow (.atom 0) 8)) (.mul (.mul (.mul (.mul (.mul (.lit 40) (.atom 2)) (.atom 43)) (.pow (.atom 0) 8)) (.atom 52)) (.atom 41))) (.mul (.mul (.mul (.mul (.mul (.lit 32) (.atom 2)) (.atom 43)) (.pow (.atom 0) 8)) (.atom 52)) (.atom 42))) (.mul (.mul (.mul (.mul (.lit 16) (.atom 2)) (.atom 44)) (.pow (.atom 0) 8)) (.atom 52))) (.mul (.mul (.mul (.mul (.lit 8) (.atom 2)) (.atom 53)) (.pow (.atom 0) 8)) (.pow (.atom 41) 2))) (.mul (.mul (.mul (.mul (.mul (.lit 72) (.atom 2)) (.atom 53)) (.pow (.atom 0) 8)) (.atom 41)) (.atom 42))) (.mul (.mul (.mul (.mul (.lit 32) (.atom 2)) (.atom 53)) (.pow (.atom 0) 8)) (.pow (.atom 42) 2))) (.mul (.mul (.mul (.mul (.lit 16) (.atom 2)) (.atom 54)) (.pow (.atom 0) 8)) (.atom 41))) (.mul (.mul (.mul (.mul (.lit 16) (.atom 2)) (.atom 54)) (.pow (.atom 0) 8)) (.atom 42))) (.mul (.mul (.mul (.mul (.lit 24) (.atom 2)) (.pow (.atom 0) 8)) (.atom 52)) (.pow (.atom 41) 3))) (.mul (.mul (.mul (.mul (.mul (.lit 64) (.atom 2)) (.pow (.atom 0) 8)) (.atom 52)) (.pow (.atom 41) 2)) (.atom 42))) (.mul (.mul (.mul (.mul (.mul (.lit 16) (.atom 2)) (.pow (.atom 0) 8)) (.atom 52)) (.atom 41)) (.pow (.atom 42) 2)))
noncomputable def rowLift (h : Ready u m) (r : Remaining) (i : K) :=
  pval (shifted h r i) mainLiftRe+i*pval (shifted h r i) mainLiftIm
noncomputable def chipLift := ((headPair mainLiftRe mainLiftIm).plus branch).plus shiftedR.neg

theorem chipLiftre : test (wt (-1) 2 2) (wt 0 1 1) (wt 0 0 (-1)) 0 4 (-1) chipLift.re=true :=
  by decide +kernel

theorem chipLiftim : test (wt (-1) 2 2) (wt 0 1 1) (wt 0 0 (-1)) 0 4 (-1) chipLift.im=true :=
  by decide +kernel

theorem topLift (r : Remaining) (rows : FieldRows h r) (f : Weak h O e i ν ι)
    (M : ℕ) (em : M=0 ∨ M=2) (van : M=2 → ShearGd.Z h i∈O)
    (nv : Vt h i≠0) (lo : Reduces O (e*k h^M/Vt h i) 0) :
    Reduces O ((e*(k h)⁻¹^2)^4*(e*Vt h i)⁻¹*rowLift h r i) 0 := by
  have fr := f.fast r nv
  have v := readPair (i:=i) (shifted h r i) (basis_ne h r) mainLiftRe mainLiftIm
  have u := readPair (i:=i) (shifted h r i) (basis_ne h r) branchR branchI
  have z := fr.dual (as_member f.ri) ((v.add u).add (useR r rows f).neg) chipLiftre chipLiftim
  rw [zpow_zero,one_mul,zpow_neg_one,neg_zero,add_zero,
      show (e*(k h)⁻¹^2)^(4:ℤ)=(e*(k h)⁻¹^2)^4 from zpow_natCast _ 4] at z
  have b := slowR r f M em van nv lo
  convert saddW1f z (by simpa only [neg_zero] using b.neg) using 1
  unfold rowLift
  ring


end QSR.Integration.Ord.AxisField.Lower.Small0af
