import Low97
import Pair97
import Data97G

/-! The two dot products in G, divided by the common product ZJ,
in terms of the logarithmically normalized jets of Z and J. -/
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 3600000
set_option maxRecDepth 12000

variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable (h : Ready u m) (r : Remaining) {O : ValuationSubring K} {η : K}
    {co : ConstantsIn O} {v b d u₁ z₂ u₂ γ z₃ u₃ : ResidueField O} {i : ℂ}

theorem g98 (chart : Chart95 h r O co v η i b d) (pt : Points96 h O η i u₁ z₂ u₂ γ)
    (pZ : Reduces O (η^3*δ^[3] (big95 h i)/big95 h i) z₃)
    (pJ : Reduces O (η^3*δ^[3] (little95 h i)/little95 h i) u₃)
    (low : Light97 h r O η 4 face97G) : d*u₃+z₃*u₁+2*z₂*u₂=0 := by
  obtain ⟨ii,_,_,_,_,_,_,_,_,fac,_,_,_,_,_,rate,_⟩ := chart
  obtain ⟨s₁,r₂,s₂,_⟩ := pt
  have a := rate.mul pJ
  have b := pZ.mul s₁
  have c := r₂.mul s₂
  rw [div_mul_div_comm,fac] at a b c
  have actual : Reduces O (η^4 * read55 h r face97G / disc94 h r)
      (d*u₃+z₃*u₁+2*z₂*u₂) := by
    change Reduces O (η^4 * (2*(read55 h r (pair97 false 1 3) +
      read55 h r (pair97 false 2 2))) / disc94 h r) _
    rw [mul_add (2:K),(split_pair97 h r ii 1 3).1,(split_pair97 h r ii 2 2).1]
    simp only [Function.iterate_succ_apply',Function.iterate_zero_apply] at a b ⊢
    convert (a.add b).add (c.add c) using 1 <;> ring
  exact actual.unique low

end QSR.Integration.Ord.AxisField.Lower
