import Scale2o
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 1600000000
set_option maxRecDepth 250000
attribute [local instance] czW1f

namespace PackT
variable {O : ValuationSubring K} {e : K} {σ : ℕ → K}
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
  {h : Ready u m} {η : K}


theorem scaled2o (r : Remaining) (g : Jets2o h O) :
    Scaled2o O (k h)⁻¹ (symbolW0q h r) := by
  have nk : k h≠0 := inc_ne (curvature_nonzero h)
  have na : algebraMap ℂ K (m.a:ℂ)≠0 :=
    (map_ne_zero _).mpr (Complex.ofReal_ne_zero.mpr m.a_ne)
  have eq : (k h)⁻¹*basis (symbolW0q h r) = algebraMap ℂ K (m.a:ℂ) := by
    change (k h)⁻¹*(k h*algebraMap ℂ K (m.a:ℂ)) = _
    rw [inv_mul_cancel_left₀ nk]
  refine ⟨g.co,g.ik,by rw [eq,←map_inv₀];exact g.co _,by rw [eq];exact na,?_⟩
  have real (y : ℝ) : (k h)⁻¹^0*realInclusion y∈O := by
    rw [pow_zero,one_mul]
    exact g.co _
  intro i hi
  interval_cases i
  · exact g.jk 0
  · exact g.jj 0
  · exact real (m.a)
  · exact real (m.b)
  · exact real (m.lam)
  · exact real (r.K₀)
  · exact real (r.p₂ 0)
  · exact real (r.p₂ 1)
  · exact real (r.p₂ 2)
  · exact real (r.m₂ 0)
  · exact real (r.m₂ 1)
  · exact real (r.m₂ 2)
  · exact real (r.f₃ 0)
  · exact real (r.f₃ 1)
  · exact real (r.f₃ 2)
  · exact real (r.f₃ 3)
  · exact real (r.n₂)
  · exact g.jk 1
  · exact g.jk 2
  · exact g.jk 3
  · exact g.jk 4
  · exact g.jk 5
  · exact g.jk 6
  · exact g.jj 1
  · exact g.jj 2
  · exact g.jj 3
  · exact g.jj 4
  · exact g.jj 5
  · exact g.jj 6
  · exact real r.C₂
  · exact real (r.m₃ 0)
  · exact real (r.m₃ 1)
  · exact real (r.m₃ 2)
  · exact real (r.m₃ 3)
  · exact g.jk 7
  · exact g.jj 7
  · exact real (r.f₄ 0)
  · exact real (r.f₄ 1)
  · exact real (r.f₄ 2)
  · exact real (r.f₄ 3)
  · exact real (r.f₄ 4)
  · exact (show (k h)⁻¹^0*W h∈O by rw [pow_zero,one_mul]; exact g.mw)
  · exact g.jx 0
  · exact g.jx 1
  · exact g.jx 2
  · exact g.jx 3
  · exact g.jx 4
  · exact g.jx 5
  · exact g.jx 6
  · exact g.jx 7
  · exact g.jx 8
  · exact g.jx 9
  · exact g.jt 0
  · exact g.jt 1
  · exact g.jt 2
  · exact g.jt 3
  · exact g.jt 4
  · exact g.jt 5
  · exact g.jt 6
  · exact g.jt 7
  · exact g.jt 8
  · exact g.jt 9

end PackT
end QSR.Integration.Ord.AxisField.Lower
