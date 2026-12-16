import Drift2z
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.First2z
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack First2x
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 30000000
set_option maxRecDepth 100000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {η : K} {co : ConstantsIn O}

variable {s : ℂ} {t w H : ResidueField O}

/-- Exact coefficient test on the physical representative. -/
def Last (h : Ready u m) (O : ValuationSubring K) (co : ConstantsIn O)
    (s : ℂ) (w t : ResidueField O) : Prop :=
  let I := putConstant co (-s/2)
  let j := 7077888*w/t
  Reduces O (forcing h s) (2048*I/t^3-16) ∧
  ∃ (C R : K) (c₁ c₂ b : ResidueField O),
    Reduces O C j ∧ Reduces O R b ∧
    C*(centre h s-2)+First2x.amp h s*R=0 ∧
    Pair74 h O (X h)⁻¹ 1 c₁ 0 ∧ Pair74 h O (X h)⁻¹ 1 c₂ 0 ∧
    t^3*b = -j*(69*t^3+c₁*t^2+c₂*t-384*I)

theorem read_last (nt : t≠0) (nw : w≠0)
    (mz : z2g h s ∈ intrinsic h) (nz : z2g h s ≠ 0) (na : First2x.amp h s ≠ 0)
    (pp : Reduces O (P h) (-2)) (mc : Reduces O (centre h s) 2)
    (hd : Reduces O (First2x.shift h s/First2x.amp h s) H)
    (terms : Last h O co s w t) : StationaryJet h O co s t H := by
  letI : CharZero (ResidueField O) := co.characteristic
  obtain ⟨coef,C,R,c₁,c₂,b,cc,rr,eq,d₁,d₂,obs⟩ := terms
  have nj : 7077888*w/t≠0 := div_ne_zero (mul_ne_zero (by norm_num) nw) nt
  have nc := cc.nonzero nj
  have rate : offset h s = -R/C := by
    apply (div_eq_div_iff na nc).mpr
    linear_combination eq
  have rd := rr.neg.div cc nj
  rw [←rate] at rd
  let Y := -b/(7077888*w/t)
  have dy : Reduces O ((X h)⁻¹*δ (offset h s))
      ((2*(-2)-2*2)*Y+(-2)*(H)/4+(2048*putConstant co (-s/2)/t^3-16)) := by
    rw [drift h s nz na]
    have two : Reduces O 2 2 := by simpa only [map_ofNat] using co.specialize (2:ℂ)
    have four : Reduces O 4 4 := by simpa only [map_ofNat] using co.specialize (4:ℂ)
    exact ((((two.mul pp).sub (two.mul mc)).mul rd).add
      ((pp.mul hd).div four (by norm_num))).add coef
  refine ⟨c₁,c₂,Y,_,d₁,d₂,mem_offset h s mz,rd,dy,?_,?_⟩
  · apply mul_right_cancel₀ nj
    rw [mul_assoc,show Y*(7077888*w/t) = -b from div_mul_cancel₀ _ nj]
    linear_combination -obs
  ring

end QSR.Integration.Ord.AxisField.Lower.First2z
