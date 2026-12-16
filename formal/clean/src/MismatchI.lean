import PhysicalI
import RatioI
import CloseI
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.ScaleI
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack First2x
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 45000000
set_option maxRecDepth 110000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {η : K} {co : ConstantsIn O}
variable {v t p c q e Q w n b M : ResidueField O} {s : ℂ}


theorem mismatch (nt : t≠0) (ns : putConstant co s≠0)
    (coef : Reduces O (First2z.forcing h s) (2048*putConstant co (-s/4)/t^3-16)) :
    ¬ First2z.Last h O co s w t := by
  letI : CharZero (ResidueField O) := co.characteristic
  intro wrong
  have hh := coef.unique wrong.1
  rw [map_div₀,map_neg,map_ofNat,map_div₀,map_neg,map_ofNat] at hh
  have hd := (div_left_inj' (pow_ne_zero 3 nt)).mp (sub_left_inj.mp hh)
  apply ns
  linear_combination hd / 512

theorem ratios (co : ConstantsIn O) (hn : n≠0) (rn : Reduces O (centre h s) n)
    (sd : Reduces O (shift h s) 0) (bounds : Bounds h O s) : Ratios h O s n := by
  letI : CharZero (ResidueField O) := co.characteristic
  have two : Reduces O 2 2 := by simpa only [map_ofNat] using co.specialize (2:ℂ)
  intro nd small
  exact ⟨quotient co nd sd small (two.mul rn) (mul_ne_zero (by norm_num) hn) bounds.2.2.1,
    quotient co nd sd small rn hn bounds.2.2.2⟩

end QSR.Integration.Ord.AxisField.Lower.ScaleI
