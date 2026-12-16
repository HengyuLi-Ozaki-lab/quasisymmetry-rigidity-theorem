import FinalTN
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
namespace CommonTO
open FaceZ





open Time0s Time0t EndW0r CommonTN
open CommonTJ (track regularTrack inField clockTrack)
open Set Filter
open scoped Topology
variable {c a A j t : ℝ} {r : Remaining}

theorem actual (u : Profile h r c t) :
    CommonTN.Pair (track m) (fun s=>track m s*Pivot.W m s) c 0 0
      (m.a*(m.lam-2*t)/2) m.a (m.a*m.b) := by
  apply real_pair h u.nc
  · rw [balance,u.speed,map_zero]
    ring
  · have un : U₀ h≠0 := pow_ne_zero _ (inc_ne (curvature_nonzero h))
    have v := u.law
    rw [u.speed] at v
    rw [energy,Z₀,K₀,map_zero,map_div₀,map_mul,map_sub,map_mul,map_ofNat]
    apply mul_left_cancel₀ un
    rw [mul_add,mul_sub,mul_div_cancel₀ _ un]
    linear_combination v/4

theorem increasing {x y : ℝ} (na : a≠0) (pc : 0<c) (nj : j<0)
    (xe : 0≤x) (ye : 0≤y)
    (hx : x^3/c-A*x^2+j*x-a^2=0) (hy : y^3/c-A*y^2+j*y-a^2=0) :
    x=y := by
  have xu : 0<x := lt_of_le_of_ne xe (by
    intro eq
    rw [←eq] at hx
    have : a^2=0 := by linear_combination -hx
    exact na (sq_eq_zero_iff.mp this))
  have yu : 0<y := lt_of_le_of_ne ye (by
    intro eq
    rw [←eq] at hy
    have : a^2=0 := by linear_combination -hy
    exact na (sq_eq_zero_iff.mp this))
  have pp : 0< x^2*y^2/c+(-j)*x*y+a^2*(x+y) := by
    have nj' := neg_pos.mpr nj
    positivity
  apply mul_left_cancel₀ pp.ne'
  linear_combination y^2*hx-x^2*hy

theorem no_period {x y : ℝ → ℝ} (na : a≠0) (pc : 0<c) (nj : j<0)
    (non : ∀ t, 0≤x t) (ax : ∀ t, AnalyticAt ℝ x t)
    (free : ∀ s, ¬ (∀ᶠ t in 𝓝 s, x t=x s))
    (per : ∃ t, t≠0 ∧ Function.Periodic x t)
    (f : CommonTN.Pair x y c 0 0 j a A) : False := by
  have root (s : ℝ) (d : deriv x s=0) : x s^3/c-A*x s^2+j*x s-a^2=0 := by
    obtain ⟨l,r⟩ := f s
    rw [d] at l
    linear_combination l/4-r
  obtain ⟨u,nu,pu⟩ := per
  have cx : Continuous x := continuous_iff_continuousAt.mpr fun t => (ax t).continuousAt
  have z := pu.compact_of_continuous nu cx
  obtain ⟨_,⟨s,rfl⟩,lo⟩ := z.exists_isMinOn (range_nonempty _) continuousOn_id
  obtain ⟨_,⟨t,rfl⟩,hi⟩ := z.exists_isMaxOn (range_nonempty _) continuousOn_id
  have l (u : ℝ) : x s≤x u := lo (mem_range_self _)
  have h (u : ℝ) : x u≤x t := hi (mem_range_self _)
  have ls : IsLocalMin x s := Eventually.of_forall l
  have ht : IsLocalMax x t := Eventually.of_forall h
  have e := increasing na pc nj (non s) (non t) (root s ls.deriv_eq_zero) (root t ht.deriv_eq_zero)
  exact free s (Eventually.of_forall fun u => le_antisymm ((h u).trans_eq e.symm) (l u))

theorem no_positive (u : Profile h r (583/5) t) (co : ConstantsIn O) (out : k h∉O)
    (lt : m.a*(m.lam-2*t)<0) : False :=
  no_period m.a_ne (by norm_num : (0:ℝ)<583/5) (div_neg_of_neg_of_pos lt (by norm_num))
    (fun s=>sq_nonneg (Pivot.k m s)) (regularTrack h) (free co out)
    (clockTrack h) (actual u)

end CommonTO
end QSR.Integration.Ord.AxisField.Lower
