import RowsI
import Final2aa
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.ChangeI
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack First2x
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 45000000
set_option maxRecDepth 110000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {η : K} {co : ConstantsIn O}
variable {v t p c q e Q w n b M : ResidueField O} {s : ℂ}

open First2z

theorem common_div {x y A B l : K} {u j : ResidueField O}
    (r : Reduces O l 1) (f : B=A*l) (sy : Reduces O (y/B) u)
    (ds : Reduces O ((y-x)/A) j) : Reduces O (x/A) (u-j) := by
  have p := (sy.mul r).sub ds
  rw [mul_one] at p
  rw [f] at p
  have nl := r.nonzero one_ne_zero
  rw [div_mul_eq_div_div,div_mul_cancel₀ _ nl, sub_div, sub_sub_cancel] at p
  exact p

theorem halves (co : ConstantsIn O) (s : ℂ) :
    putConstant co (-s/2)=2*putConstant co (-s/4) := by
  rw [show -s/2=2*(-s/4) by ring,map_mul,map_ofNat]

theorem take_H (co : ConstantsIn O) (s : ℂ) {l : K}
    (r : Reduces O l 1) (f : ampN h s=First2x.amp h s*l)
    (sy : Reduces O (shiftN h s/ampN h s) (1024*putConstant co (-s/2)/t^3+16-64*w/t))
    (ds : Reduces O (Dstep h s) (128*putConstant co (-s/2)*2^2/t^3)) :
    Reduces O (First2x.shift h s/First2x.amp h s) (1024*putConstant co (-s/4)/t^3+16-64*w/t) := by
  convert common_div r f sy ds using 1
  rw [halves]
  ring

theorem take_Y (co : ConstantsIn O) (s : ℂ) {l : K} {c₁ c₂ Y : ResidueField O}
    (nt : t ≠ 0)
    (r : Reduces O l 1) (f : ampN h s=First2x.amp h s*l)
    (sy : Reduces O ((centreN h s-2)/ampN h s) Y)
    (ds : Reduces O (Mstep h s) (-(2+4)*(8*putConstant co (-s/2)*2^2/t^3)))
    (jet : t^3*Y=69*t^3+c₁*t^2+c₂*t-384*putConstant co (-s/2)) :
    ∃ y, Reduces O (offset h s) y ∧ t^3*y=69*t^3+c₁*t^2+c₂*t-384*putConstant co (-s/4) := by
  unfold Mstep at ds
  rw [←sub_sub_sub_cancel_right (centreN h s) (centre h s) 2] at ds
  refine ⟨_,common_div r f sy ds,?_⟩
  rw [halves] at jet ⊢
  generalize putConstant co (-s/4) = I at jet ⊢
  have p := div_mul_cancel₀ (8*(2*I)*2^2) (pow_ne_zero 3 nt)
  linear_combination jet+6*p

end QSR.Integration.Ord.AxisField.Lower.ChangeI
