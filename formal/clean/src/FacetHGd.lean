import FilterGd
import PullGd
import CutH0Gd
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.ShearGd
open QSR.Target QSR.LocalJet Third IsLocalRing Fast PackT FaceZ ShearGc
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 280000000
set_option maxRecDepth 170000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K}
variable {e i s t : K} {κ ι : ResidueField O}

noncomputable def resH : Dual := (Dual.eval pull rawH0)
noncomputable def resHRe : Term55 := (.add (.sub (.add (.sub (.mul (.mul (.mul (.mul (.neg (.lit 12)) (.atom 2)) (.atom 53)) (.pow (.atom 0) 4)) (.pow (.atom 41) 3)) (.mul (.mul (.mul (.mul (.lit 132) (.atom 2)) (.atom 54)) (.pow (.atom 0) 4)) (.pow (.atom 41) 2))) (.mul (.mul (.mul (.mul (.lit 24) (.atom 2)) (.pow (.atom 0) 4)) (.atom 55)) (.atom 41))) (.mul (.mul (.mul (.mul (.lit 144) (.atom 2)) (.pow (.atom 0) 4)) (.atom 7)) (.pow (.atom 41) 3))) (.mul (.mul (.mul (.mul (.lit 828) (.atom 2)) (.pow (.atom 0) 4)) (.atom 52)) (.pow (.atom 41) 4)))
noncomputable def resHIm : Term55 := (.add (.sub (.add (.sub (.mul (.mul (.mul (.mul (.mul (.lit 3) (.atom 2)) (.atom 3)) (.pow (.atom 0) 6)) (.atom 4)) (.pow (.atom 41) 3)) (.mul (.mul (.mul (.mul (.lit 12) (.atom 2)) (.pow (.atom 0) 6)) (.atom 6)) (.pow (.atom 41) 3))) (.mul (.mul (.mul (.lit 18) (.atom 2)) (.pow (.atom 0) 6)) (.pow (.atom 41) 3))) (.mul (.mul (.mul (.mul (.lit 24) (.atom 2)) (.pow (.atom 0) 4)) (.pow (.atom 4) 2)) (.pow (.atom 41) 3))) (.mul (.mul (.mul (.mul (.lit 6) (.atom 3)) (.pow (.atom 0) 6)) (.atom 8)) (.pow (.atom 41) 3)))
noncomputable def resHAt (h : Ready u m) (r : Remaining) (i : K) :=
  pval (shifted h r i) resHRe+i*pval (shifted h r i) resHIm

theorem resH_good (f : Origin h O e i κ ι) (r : Remaining) :
    Dual.Valid (shifted h r i) i ((readW0q h r rawH0)) resH := (Dual.subst f.sq (f.valid r) rawH0 rawH0_ring)

theorem resH_low (r : Remaining) (rows : FieldRows h r) (f : Origin h O e i κ ι) :
    Reduces O (e^3*((readW0q h r rawH0))) 0 := by
  exact rawH0_small r rows f.toLocal (as_member f.ti)

theorem resHReadRe :
    low (1,-1) (1,-1) 3 3 ((runCode resHRe).plus resH.re.neg)=true :=
  by decide +kernel

theorem resHReadIm :
    low (1,-1) (1,-1) 3 3 ((runCode resHIm).plus resH.im.neg)=true :=
  by decide +kernel

theorem resH_Read (r : Remaining) (rows : FieldRows h r) (f : Origin h O e i κ ι)
    (mt : Vt h i/e ∈ O) : Reduces O (e^3*resHAt h r i) 0 := by
  have sf := shifted_frame (t:=1) r f (1,-1) (1,-1) f.te (.inr ⟨rfl,rfl⟩) (mul_one _).symm
    (by simpa only [zpow_one,mul_one] using as_member f.hx)
    (by simpa only [zpow_neg_one,one_zpow,inv_one,mul_one,div_eq_mul_inv,mul_comm] using mt)
  have un : Reduces O (e^3*1^3*((readW0q h r rawH0))) 0 := by
    rw [one_pow,mul_one]
    exact resH_low r rows f
  simpa only [one_pow,mul_one] using
    translated sf (quiet r f sf (mul_one _).symm rfl rfl) (as_member f.ri)
      (resH_good f r) un resHRe resHIm resHReadRe resHReadIm

end QSR.Integration.Ord.AxisField.Lower.ShearGd
