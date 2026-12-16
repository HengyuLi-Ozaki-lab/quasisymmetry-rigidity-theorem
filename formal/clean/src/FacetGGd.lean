import FilterGd
import PullGd
import CutG0Gd
import CutG1Gd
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

noncomputable def resG : Dual := (Dual.eval pull rawG0).plus (Dual.eval pull rawG1).rotate
noncomputable def resGRe : Term55 := (.add (.add (.sub (.sub (.add (.add (.add (.sub (.sub (.mul (.mul (.mul (.mul (.mul (.lit 68) (.pow (.atom 2) 2)) (.atom 3)) (.pow (.atom 0) 6)) (.atom 4)) (.pow (.atom 41) 4)) (.mul (.mul (.mul (.mul (.lit 272) (.pow (.atom 2) 2)) (.pow (.atom 0) 6)) (.atom 6)) (.pow (.atom 41) 4))) (.mul (.mul (.mul (.lit 122) (.pow (.atom 2) 2)) (.pow (.atom 0) 6)) (.pow (.atom 41) 4))) (.mul (.mul (.mul (.mul (.lit 58) (.pow (.atom 2) 2)) (.pow (.atom 0) 4)) (.pow (.atom 4) 2)) (.pow (.atom 41) 4))) (.mul (.mul (.mul (.mul (.mul (.lit 3) (.atom 2)) (.atom 3)) (.pow (.atom 0) 8)) (.pow (.atom 4) 2)) (.pow (.atom 41) 4))) (.mul (.mul (.mul (.mul (.mul (.lit 136) (.atom 2)) (.atom 3)) (.pow (.atom 0) 6)) (.atom 8)) (.pow (.atom 41) 4))) (.mul (.mul (.mul (.mul (.mul (.lit 12) (.atom 2)) (.pow (.atom 0) 8)) (.atom 4)) (.atom 6)) (.pow (.atom 41) 4))) (.mul (.mul (.mul (.mul (.lit 12) (.atom 2)) (.pow (.atom 0) 8)) (.atom 4)) (.pow (.atom 41) 4))) (.mul (.mul (.mul (.mul (.lit 6) (.atom 2)) (.pow (.atom 0) 6)) (.pow (.atom 4) 3)) (.pow (.atom 41) 4))) (.mul (.mul (.mul (.mul (.mul (.lit 6) (.atom 3)) (.pow (.atom 0) 8)) (.atom 4)) (.atom 8)) (.pow (.atom 41) 4)))
noncomputable def resGIm : Term55 := (.sub (.sub (.sub (.add (.sub (.add (.sub (.add (.sub (.sub (.sub (.sub (.sub (.add (.mul (.mul (.mul (.mul (.lit 1276) (.pow (.atom 2) 2)) (.atom 53)) (.pow (.atom 0) 4)) (.pow (.atom 41) 4)) (.mul (.mul (.mul (.mul (.lit 524) (.pow (.atom 2) 2)) (.atom 54)) (.pow (.atom 0) 4)) (.pow (.atom 41) 3))) (.mul (.mul (.mul (.mul (.lit 744) (.pow (.atom 2) 2)) (.pow (.atom 0) 4)) (.atom 55)) (.pow (.atom 41) 2))) (.mul (.mul (.mul (.mul (.lit 348) (.pow (.atom 2) 2)) (.pow (.atom 0) 4)) (.atom 7)) (.pow (.atom 41) 4))) (.mul (.mul (.mul (.mul (.lit 3540) (.pow (.atom 2) 2)) (.pow (.atom 0) 4)) (.atom 52)) (.pow (.atom 41) 5))) (.mul (.mul (.mul (.mul (.lit 128) (.pow (.atom 2) 2)) (.pow (.atom 0) 4)) (.atom 41)) (.atom 56))) (.mul (.mul (.mul (.mul (.mul (.lit 138) (.atom 2)) (.atom 53)) (.pow (.atom 0) 6)) (.atom 4)) (.pow (.atom 41) 4))) (.mul (.mul (.mul (.mul (.mul (.lit 174) (.atom 2)) (.atom 54)) (.pow (.atom 0) 6)) (.atom 4)) (.pow (.atom 41) 3))) (.mul (.mul (.mul (.mul (.mul (.lit 36) (.atom 2)) (.pow (.atom 0) 6)) (.atom 4)) (.atom 7)) (.pow (.atom 41) 4))) (.mul (.mul (.mul (.mul (.mul (.lit 90) (.atom 2)) (.pow (.atom 0) 6)) (.atom 4)) (.atom 52)) (.pow (.atom 41) 5))) (.mul (.mul (.mul (.mul (.mul (.lit 24) (.atom 2)) (.pow (.atom 0) 6)) (.atom 4)) (.atom 41)) (.atom 56))) (.mul (.mul (.mul (.mul (.lit 36) (.atom 53)) (.pow (.atom 0) 6)) (.atom 8)) (.pow (.atom 41) 4))) (.mul (.mul (.mul (.mul (.lit 36) (.atom 54)) (.pow (.atom 0) 6)) (.atom 8)) (.pow (.atom 41) 3))) (.mul (.mul (.mul (.mul (.lit 24) (.pow (.atom 0) 6)) (.atom 55)) (.atom 8)) (.pow (.atom 41) 2))) (.mul (.mul (.mul (.mul (.lit 36) (.pow (.atom 0) 6)) (.atom 8)) (.atom 52)) (.pow (.atom 41) 5)))
noncomputable def resGAt (h : Ready u m) (r : Remaining) (i : K) :=
  pval (shifted h r i) resGRe+i*pval (shifted h r i) resGIm

theorem resG_good (f : Origin h O e i κ ι) (r : Remaining) :
    Dual.Valid (shifted h r i) i ((readW0q h r rawG0) + i*(readW0q h r rawG1)) resG := (Dual.subst f.sq (f.valid r) rawG0 rawG0_ring).add ((Dual.subst f.sq (f.valid r) rawG1 rawG1_ring).rot f.sq)

theorem resG_low (r : Remaining) (rows : FieldRows h r) (f : Origin h O e i κ ι) :
    Reduces O (e^4*((readW0q h r rawG0) + i*(readW0q h r rawG1))) 0 := by
  have x0 := rawG0_small r rows f.toLocal (as_member f.ti)
  have x1 := rawG1_small r rows f.toLocal (as_member f.ti)
  convert saddW1f x0 (smulW1f x1 (as_member f.ri)) using 1
  ring

theorem resGReadRe :
    low (1,-1) (1,-1) 4 4 ((runCode resGRe).plus resG.re.neg)=true :=
  by decide +kernel

theorem resGReadIm :
    low (1,-1) (1,-1) 4 4 ((runCode resGIm).plus resG.im.neg)=true :=
  by decide +kernel

theorem resG_Read (r : Remaining) (rows : FieldRows h r) (f : Origin h O e i κ ι)
    (mt : Vt h i/e ∈ O) : Reduces O (e^4*resGAt h r i) 0 := by
  have sf := shifted_frame (t:=1) r f (1,-1) (1,-1) f.te (.inr ⟨rfl,rfl⟩) (mul_one _).symm
    (by simpa only [zpow_one,mul_one] using as_member f.hx)
    (by simpa only [zpow_neg_one,one_zpow,inv_one,mul_one,div_eq_mul_inv,mul_comm] using mt)
  have un : Reduces O (e^4*1^4*((readW0q h r rawG0) + i*(readW0q h r rawG1))) 0 := by
    rw [one_pow,mul_one]
    exact resG_low r rows f
  simpa only [one_pow,mul_one] using
    translated sf (quiet r f sf (mul_one _).symm rfl rfl) (as_member f.ri)
      (resG_good f r) un resGRe resGIm resGReadRe resGReadIm

end QSR.Integration.Ord.AxisField.Lower.ShearGd
