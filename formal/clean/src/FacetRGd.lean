import FilterGd
import PullGd
import CutR0Gd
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

noncomputable def resR : Dual := (Dual.eval pull rawR0)
noncomputable def resRRe : Term55 := (.add (.add (.sub (.sub (.mul (.mul (.mul (.mul (.atom 2) (.atom 3)) (.pow (.atom 0) 6)) (.atom 4)) (.pow (.atom 41) 2)) (.mul (.mul (.mul (.mul (.lit 4) (.atom 2)) (.pow (.atom 0) 6)) (.atom 6)) (.pow (.atom 41) 2))) (.mul (.mul (.mul (.lit 4) (.atom 2)) (.pow (.atom 0) 6)) (.pow (.atom 41) 2))) (.mul (.mul (.mul (.mul (.lit 2) (.atom 2)) (.pow (.atom 0) 4)) (.pow (.atom 4) 2)) (.pow (.atom 41) 2))) (.mul (.mul (.mul (.mul (.lit 2) (.atom 3)) (.pow (.atom 0) 6)) (.atom 8)) (.pow (.atom 41) 2)))
noncomputable def resRIm : Term55 := (.sub (.sub (.add (.mul (.mul (.mul (.mul (.lit 8) (.atom 2)) (.atom 53)) (.pow (.atom 0) 4)) (.pow (.atom 41) 2)) (.mul (.mul (.mul (.mul (.lit 16) (.atom 2)) (.atom 54)) (.pow (.atom 0) 4)) (.atom 41))) (.mul (.mul (.mul (.mul (.lit 12) (.atom 2)) (.pow (.atom 0) 4)) (.atom 7)) (.pow (.atom 41) 2))) (.mul (.mul (.mul (.mul (.lit 24) (.atom 2)) (.pow (.atom 0) 4)) (.atom 52)) (.pow (.atom 41) 3)))
noncomputable def resRAt (h : Ready u m) (r : Remaining) (i : K) :=
  pval (shifted h r i) resRRe+i*pval (shifted h r i) resRIm

theorem resR_good (f : Origin h O e i κ ι) (r : Remaining) :
    Dual.Valid (shifted h r i) i ((readW0q h r rawR0)) resR := (Dual.subst f.sq (f.valid r) rawR0 rawR0_ring)

theorem resR_low (r : Remaining) (rows : FieldRows h r) (f : Origin h O e i κ ι) :
    Reduces O (e^2*((readW0q h r rawR0))) 0 := by
  exact rawR0_small r rows f.toLocal (as_member f.ti)

theorem resRReadRe :
    low (1,-1) (1,-1) 2 2 ((runCode resRRe).plus resR.re.neg)=true :=
  by decide +kernel

theorem resRReadIm :
    low (1,-1) (1,-1) 2 2 ((runCode resRIm).plus resR.im.neg)=true :=
  by decide +kernel

theorem resR_Read (r : Remaining) (rows : FieldRows h r) (f : Origin h O e i κ ι)
    (mt : Vt h i/e ∈ O) : Reduces O (e^2*resRAt h r i) 0 := by
  have sf := shifted_frame (t:=1) r f (1,-1) (1,-1) f.te (.inr ⟨rfl,rfl⟩) (mul_one _).symm
    (by simpa only [zpow_one,mul_one] using as_member f.hx)
    (by simpa only [zpow_neg_one,one_zpow,inv_one,mul_one,div_eq_mul_inv,mul_comm] using mt)
  have un : Reduces O (e^2*1^2*((readW0q h r rawR0))) 0 := by
    rw [one_pow,mul_one]
    exact resR_low r rows f
  simpa only [one_pow,mul_one] using
    translated sf (quiet r f sf (mul_one _).symm rfl rfl) (as_member f.ri)
      (resR_good f r) un resRRe resRIm resRReadRe resRReadIm

end QSR.Integration.Ord.AxisField.Lower.ShearGd
