import ExtremeTJ
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast PackT
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 720000000
set_option maxRecDepth 200000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {e : K}
namespace CommonTN
open FaceZ





open Set Filter
open scoped Topology

variable {c g d j a A : ℝ} {x y : ℝ → ℝ}

def Pair (x y : ℝ → ℝ) (c g d j a A : ℝ) : Prop :=
  ∀ t, (deriv x t+2*y t)^2-4*c*g^2*x t=d ∧
    y t^2=x t^3/c-(g+A)*x t^2+j*x t-a^2

theorem at_critical (ax : ∀ t, AnalyticAt ℝ x t)
    (cy : Continuous y)
    (free : ∀ s, ¬ (∀ᶠ t in 𝓝 s, x t=x s))
    (f : Pair x y c g d j a A) {s : ℝ} (dx : deriv x s=0) :
    -4*c*g^2*x s=d := by
  obtain ⟨l,r⟩ := f s
  rw [dx,zero_add] at l
  suffices z : y s=0 by
    rw [z] at l
    linear_combination l
  by_contra n
  apply free s
  have q : Differentiable ℝ x := fun t => (ax t).differentiableAt
  have cx := q.continuous
  have cdx : Continuous (deriv x) := continuous_iff_continuousAt.mpr
    fun t => (ax t).deriv.continuousAt
  let D := fun t => deriv x t+4*y t
  let N := fun t => 4*((x t^2+x t*x s+x s^2)/c-(g+A)*(x t+x s)+j-c*g^2)
  have cd : Continuous D := cdx.add (continuous_const.mul cy)
  have cn : Continuous N := by
    unfold N
    fun_prop
  have ds : D s≠0 := by
    unfold D
    rw [dx,zero_add]
    exact mul_ne_zero (by norm_num) n
  apply CommonTJ.flat q cd cn ds
  intro t
  unfold D N
  linear_combination (f t).1-l-4*(f t).2+4*r

theorem centered (ax : ∀ t, AnalyticAt ℝ x t) (cy : Continuous y)
    (free : ∀ s, ¬ (∀ᶠ t in 𝓝 s, x t=x s))
    (per : ∃ t, t≠0 ∧ Function.Periodic x t)
    (f : Pair x y c g d j a A) (nc : c≠0) :
    g=0 ∧ d=0 := by
  obtain ⟨u,nu,pu⟩ := per
  have cx : Continuous x := continuous_iff_continuousAt.mpr fun t => (ax t).continuousAt
  have z := pu.compact_of_continuous nu cx
  obtain ⟨_,⟨s,rfl⟩,lo⟩ := z.exists_isMinOn (range_nonempty _) continuousOn_id
  obtain ⟨_,⟨t,rfl⟩,hi⟩ := z.exists_isMaxOn (range_nonempty _) continuousOn_id
  have l (u : ℝ) : x s≤x u := lo (mem_range_self _)
  have h (u : ℝ) : x u≤x t := hi (mem_range_self _)
  have ls : IsLocalMin x s := Eventually.of_forall l
  have ht : IsLocalMax x t := Eventually.of_forall h
  have w := at_critical ax cy free f ls.deriv_eq_zero
  have v := at_critical ax cy free f ht.deriv_eq_zero
  suffices g=0 by
    refine ⟨this,?_⟩
    rw [this] at w
    linear_combination -w
  by_contra ng
  have n : -4*c*g^2≠0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) nc) (pow_ne_zero _ ng)
  have e := mul_left_cancel₀ n (w.trans v.symm)
  exact free s (Eventually.of_forall fun u => le_antisymm ((h u).trans_eq e.symm) (l u))

end CommonTN
end QSR.Integration.Ord.AxisField.Lower
