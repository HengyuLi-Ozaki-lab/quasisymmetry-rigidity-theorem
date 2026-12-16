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

noncomputable def resL : Dual := (Dual.eval pull rawR0)
noncomputable def resLRe : Term55 := (.lit 0)
noncomputable def resLIm : Term55 := (.sub (.add (.mul (.mul (.mul (.mul (.lit 8) (.atom 2)) (.atom 53)) (.pow (.atom 0) 4)) (.pow (.atom 41) 2)) (.mul (.mul (.mul (.mul (.lit 16) (.atom 2)) (.atom 54)) (.pow (.atom 0) 4)) (.atom 41))) (.mul (.mul (.mul (.mul (.lit 24) (.atom 2)) (.pow (.atom 0) 4)) (.atom 52)) (.pow (.atom 41) 3)))
noncomputable def resLAt (h : Ready u m) (r : Remaining) (i : K) :=
  pval (shifted h r i) resLRe+i*pval (shifted h r i) resLIm

theorem resL_good (f : Origin h O e i κ ι) (r : Remaining) :
    Dual.Valid (shifted h r i) i ((readW0q h r rawR0)) resL := (Dual.subst f.sq (f.valid r) rawR0 rawR0_ring)

theorem resL_low (r : Remaining) (rows : FieldRows h r) (f : Origin h O e i κ ι) :
    Reduces O (e^2*((readW0q h r rawR0))) 0 := by
  exact rawR0_small r rows f.toLocal (as_member f.ti)

theorem resLNearRe :
    low (1,-1) (1,0) 2 3 ((runCode resLRe).plus resL.re.neg)=true :=
  by decide +kernel

theorem resLNearIm :
    low (1,-1) (1,0) 2 3 ((runCode resLIm).plus resL.im.neg)=true :=
  by decide +kernel

theorem resL_Near (r : Remaining) (rows : FieldRows h r) (f : Origin h O e i κ ι)
    (sf : Frame O s t (1,-1) (1,0) (shifted h r i)) (eq : e=s*t)
    (et : s^2*t^3=e^3*(Vt h i)⁻¹) (sm : Reduces O (e/Vt h i) 0) :
    Reduces O (e^3*(Vt h i)⁻¹*resLAt h r i) 0 := by
  have un : Reduces O (s^2*t^3*((readW0q h r rawR0))) 0 := by
    rw [et]
    convert smulW1f sm (as_member (resL_low r rows f)) using 1
    rw [div_eq_mul_inv]
    ring
  rw [←et]
  exact translated sf (quiet r f sf eq rfl rfl) (as_member f.ri)
    (resL_good f r) un resLRe resLIm resLNearRe resLNearIm

theorem resLMidRe :
    low (1,0) (1,0) 3 3 ((runCode resLRe).plus resL.re.neg)=true :=
  by decide +kernel

theorem resLMidIm :
    low (1,0) (1,0) 3 3 ((runCode resLIm).plus resL.im.neg)=true :=
  by decide +kernel

theorem resL_Mid (r : Remaining) (rows : FieldRows h r) (f : Origin h O e i κ ι)
    (sf : Frame O e 1 (1,0) (1,0) (shifted h r i)) (mv : (Vt h i)⁻¹ ∈ O) :
    Reduces O (e^3*(Vt h i)⁻¹*resLAt h r i) 0 := by
  have un : Reduces O (e^3*1^3*((readW0q h r rawR0))) 0 := by
    rw [one_pow,mul_one]
    convert smulW1f f.te (as_member (resL_low r rows f)) using 1
    ring
  have z := translated sf (quiet r f sf (mul_one _).symm rfl rfl) (as_member f.ri)
    (resL_good f r) un resLRe resLIm resLMidRe resLMidIm
  rw [one_pow,mul_one] at z
  change Reduces O (e^3*resLAt h r i) 0 at z
  convert smulW1f z mv using 1
  ring

theorem resLFarRe :
    low (1,0) (1,1) 3 4 ((runCode resLRe).plus resL.re.neg)=true :=
  by decide +kernel

theorem resLFarIm :
    low (1,0) (1,1) 3 4 ((runCode resLIm).plus resL.im.neg)=true :=
  by decide +kernel

theorem resL_Far (r : Remaining) (rows : FieldRows h r) (f : Origin h O e i κ ι)
    (sf : Frame O s t (1,0) (1,1) (shifted h r i)) (eq : e=s*t)
    (et : s^3*t^4=e^3*(Vt h i)⁻¹) (sm : Reduces O (e/Vt h i) 0) :
    Reduces O (e^3*(Vt h i)⁻¹*resLAt h r i) 0 := by
  have un : Reduces O (s^3*t^4*((readW0q h r rawR0))) 0 := by
    rw [et]
    convert smulW1f sm (as_member (resL_low r rows f)) using 1
    rw [div_eq_mul_inv]
    ring
  rw [←et]
  exact translated sf (quiet r f sf eq rfl rfl) (as_member f.ri)
    (resL_good f r) un resLRe resLIm resLFarRe resLFarIm

end QSR.Integration.Ord.AxisField.Lower.ShearGd
