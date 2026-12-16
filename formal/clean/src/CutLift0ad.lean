import Rest0ad
import SourceH0ad
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.Triple0ac
open QSR.Target QSR.LocalJet Third IsLocalRing Fast PackT FaceZ ShearGd Faint0ab
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 280000000
set_option maxRecDepth 170000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K}
variable {e i s t : K} {ν : ℚ} {ι : ResidueField O}

noncomputable def mainLiftRe : Term55 := (.add (.sub (.add (.sub (.add (.sub (.add (.sub (.add (.sub (.add (.sub (.add (.sub (.add (.sub (.add (.sub (.sub (.add (.mul (.mul (.mul (.mul (.lit 96) (.pow (.atom 2) 2)) (.pow (.atom 43) 2)) (.pow (.atom 0) 10)) (.atom 52)) (.mul (.mul (.mul (.mul (.mul (.lit 96) (.pow (.atom 2) 2)) (.atom 43)) (.atom 53)) (.pow (.atom 0) 10)) (.atom 41))) (.mul (.mul (.mul (.mul (.mul (.lit 96) (.pow (.atom 2) 2)) (.atom 43)) (.atom 53)) (.pow (.atom 0) 10)) (.atom 42))) (.mul (.mul (.mul (.mul (.lit 48) (.pow (.atom 2) 2)) (.atom 43)) (.atom 54)) (.pow (.atom 0) 10))) (.mul (.mul (.mul (.mul (.mul (.lit 792) (.pow (.atom 2) 2)) (.atom 43)) (.pow (.atom 0) 10)) (.atom 52)) (.pow (.atom 41) 2))) (.mul (.mul (.mul (.mul (.mul (.mul (.lit 480) (.pow (.atom 2) 2)) (.atom 43)) (.pow (.atom 0) 10)) (.atom 52)) (.atom 41)) (.atom 42))) (.mul (.mul (.mul (.mul (.lit 48) (.pow (.atom 2) 2)) (.atom 44)) (.atom 53)) (.pow (.atom 0) 10))) (.mul (.mul (.mul (.mul (.mul (.lit 216) (.pow (.atom 2) 2)) (.atom 44)) (.pow (.atom 0) 10)) (.atom 52)) (.atom 41))) (.mul (.mul (.mul (.mul (.mul (.lit 96) (.pow (.atom 2) 2)) (.atom 44)) (.pow (.atom 0) 10)) (.atom 52)) (.atom 42))) (.mul (.mul (.mul (.mul (.lit 24) (.pow (.atom 2) 2)) (.atom 53)) (.pow (.atom 0) 10)) (.pow (.atom 41) 3))) (.mul (.mul (.mul (.mul (.mul (.lit 72) (.pow (.atom 2) 2)) (.atom 53)) (.pow (.atom 0) 10)) (.pow (.atom 41) 2)) (.atom 42))) (.mul (.mul (.mul (.mul (.mul (.lit 144) (.pow (.atom 2) 2)) (.atom 53)) (.pow (.atom 0) 10)) (.atom 41)) (.pow (.atom 42) 2))) (.mul (.mul (.mul (.mul (.lit 48) (.pow (.atom 2) 2)) (.atom 45)) (.pow (.atom 0) 10)) (.atom 52))) (.mul (.mul (.mul (.mul (.lit 264) (.pow (.atom 2) 2)) (.atom 54)) (.pow (.atom 0) 10)) (.pow (.atom 41) 2))) (.mul (.mul (.mul (.mul (.mul (.lit 312) (.pow (.atom 2) 2)) (.atom 54)) (.pow (.atom 0) 10)) (.atom 41)) (.atom 42))) (.mul (.mul (.mul (.mul (.lit 96) (.pow (.atom 2) 2)) (.atom 54)) (.pow (.atom 0) 10)) (.pow (.atom 42) 2))) (.mul (.mul (.mul (.mul (.lit 48) (.pow (.atom 2) 2)) (.pow (.atom 0) 10)) (.atom 55)) (.atom 41))) (.mul (.mul (.mul (.mul (.lit 48) (.pow (.atom 2) 2)) (.pow (.atom 0) 10)) (.atom 55)) (.atom 42))) (.mul (.mul (.mul (.mul (.lit 1656) (.pow (.atom 2) 2)) (.pow (.atom 0) 10)) (.atom 52)) (.pow (.atom 41) 4))) (.mul (.mul (.mul (.mul (.mul (.lit 1152) (.pow (.atom 2) 2)) (.pow (.atom 0) 10)) (.atom 52)) (.pow (.atom 41) 3)) (.atom 42))) (.mul (.mul (.mul (.mul (.mul (.lit 240) (.pow (.atom 2) 2)) (.pow (.atom 0) 10)) (.atom 52)) (.pow (.atom 41) 2)) (.pow (.atom 42) 2)))
noncomputable def mainLiftIm : Term55 := (.lit 0)
noncomputable def rowLift (h : Ready u m) (r : Remaining) (i : K) :=
  pval (shifted h r i) mainLiftRe+i*pval (shifted h r i) mainLiftIm
noncomputable def chipLift := ((headPair mainLiftRe mainLiftIm).plus restH).plus shiftedH.neg

theorem chipLiftre : test (wt (-1) 2 2) (wt 0 1 1) (wt 0 0 (-1)) 0 5 (-1) chipLift.re=true :=
  by decide +kernel

theorem chipLiftim : test (wt (-1) 2 2) (wt 0 1 1) (wt 0 0 (-1)) 0 5 (-1) chipLift.im=true :=
  by decide +kernel

theorem topLift (r : Remaining) (rows : FieldRows h r) (f : Weak h O e i ν ι)
    (M : ℕ) (em : M=0 ∨ M=2) (van : M≠0 → m.lam=0 ∧ r.p₂ 1=0)
    (nv : Vt h i≠0) (lo : Reduces O (e*k h^M/Vt h i) 0) :
    Reduces O ((e*(k h)⁻¹^2)^5*(e*Vt h i)⁻¹*rowLift h r i) 0 := by
  have fr := f.fast r nv
  have v := readPair (i:=i) (shifted h r i) (basis_ne h r) mainLiftRe mainLiftIm
  have u := readPair (i:=i) (shifted h r i) (basis_ne h r) restR restI
  have z := fr.dual (as_member f.ri) ((v.add u).add (useH r rows f).neg) chipLiftre chipLiftim
  rw [zpow_zero,one_mul,zpow_neg_one,neg_zero,add_zero,
      show (e*(k h)⁻¹^2)^(5:ℤ)=(e*(k h)⁻¹^2)^5 from zpow_natCast _ 5] at z
  have b := slowH r f M em van nv lo
  convert saddW1f z (by simpa only [neg_zero] using b.neg) using 1
  unfold rowLift
  ring

end QSR.Integration.Ord.AxisField.Lower.Triple0ac
