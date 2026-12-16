import Cut0Sv
import Cut1Sv
import TestReSv
import TestImSv
import PullGm
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.SieveSv
open QSR.Target QSR.LocalJet Third IsLocalRing Fast PackT FaceZ ShearGc ShearGd
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 550000000
set_option maxRecDepth 240000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K}
variable {e i s t : K} {κ ι : ResidueField O}
theorem pair_good (f : Origin h O e i κ ι) (r : Remaining) :
    ShearGd.Dual.Valid (shifted h r i) i ((readW0q h r raw0) + i*(readW0q h r raw1)) pair := (ShearGm.subst f.sq (ShearGm.valid f r) raw0 raw0_ring).add ((ShearGm.subst f.sq (ShearGm.valid f r) raw1 raw1_ring).rot f.sq)

theorem pair_low (r : Remaining) (rows : FieldRows h r) (f : Origin h O e i κ ι) :
    Reduces O (e^5*((readW0q h r raw0) + i*(readW0q h r raw1))) 0 := by
  have x0 := raw0_small r rows f.toLocal (as_member f.ti)
  have x1 := raw1_small r rows f.toLocal (as_member f.ti)
  convert saddW1f x0 (smulW1f x1 (as_member f.ri)) using 1
  ring

theorem pair_Read (r : Remaining) (rows : FieldRows h r) (f : Origin h O e i κ ι)
    (mt : Vt h i/e ∈ O) : Reduces O (e^5*pairAt h r i) 0 := by
  have sf := shifted_frame (t:=1) r f (1,-1) (1,-1) f.te (.inr ⟨rfl,rfl⟩) (mul_one _).symm
    (by simpa only [zpow_one,mul_one] using as_member f.hx)
    (by simpa only [zpow_neg_one,one_zpow,inv_one,mul_one,div_eq_mul_inv,mul_comm] using mt)
  have un : Reduces O (e^5*1^5*((readW0q h r raw0) + i*(readW0q h r raw1))) 0 := by
    rw [one_pow,mul_one]
    exact pair_low r rows f
  simpa only [one_pow,mul_one] using
    translated sf (quiet r f sf (mul_one _).symm rfl rfl) (as_member f.ri)
      (pair_good f r) un pairRe pairIm pairReadRe pairReadIm


end QSR.Integration.Ord.AxisField.Lower.SieveSv
