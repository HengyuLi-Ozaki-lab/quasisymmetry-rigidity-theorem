import ScalarHc
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.MotionHc
open QSR.Target QSR.LocalJet Third IsLocalRing Fast PackT Spectrum0x Time0s Time0t EndW0r FaceZ LinearTk 
open Set Filter
open scoped Topology
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 24000000
set_option maxRecDepth 70000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ p : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {r : Remaining} {c₀ θ : ℝ}

theorem pair (d : Data179 h p r)
    (site : ∀ O : ValuationSubring K, ConstantsIn O → k h∉O →
      ∃ w t S U V₀, LinearTk.First h r O w t S U V₀)
    (defD : pred h=realInclusion c₀)
    (massD : δ (mass h)= -2*q68 h*U₀ h+realInclusion (3/2)*P h+realInclusion θ) :
    Pair188 h r := by
  have eq := zero d.tk defD massD
  obtain ⟨c,x⟩ := (constant_iff _).mp (frozen defD massD eq)
  obtain ⟨O,co,out⟩ := place_over_field ℂ d.tk
  obtain ⟨w,t,S,U,V₀,g⟩ := site O co out
  have q := g.value (2*θ)
  rw [x] at q
  have v : c = (alpha m r:ℂ) :=
    (putConstant g.site.co).injective ((g.site.co.specialize c).unique q)
  rw [v] at x
  have n : U₀ h ≠ 0 := pow_ne_zero _ (inc_ne (curvature_nonzero h))
  have a : (P h+realInclusion (2*θ))^2=realInclusion (alpha m r)*U₀ h := (div_eq_iff n).mp x
  refine ⟨-4*θ,3/2,-4*θ^2,θ,?_,?_⟩
  · change P h^2-realInclusion (alpha m r)*U₀ h-realInclusion (-4*θ)*P h=realInclusion (-4*θ^2)
    simp only [map_mul,map_neg,map_pow,map_ofNat] at a ⊢
    linear_combination a
  · rw [map_one,mul_one]
    exact massD

end QSR.Integration.Ord.AxisField.Lower.MotionHc
