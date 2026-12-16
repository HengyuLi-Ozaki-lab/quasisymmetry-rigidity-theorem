import NormalTE
import OddTE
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
namespace CommonTE
open FaceZ





open Time0s Time0t EndW0r FastGe
variable {w x t : ℂ} {r : Remaining}


theorem lifted {co : ConstantsIn O} {v T : ResidueField O}
    (s : Equal0v.Stationary h r O co v v T) (nt : T≠0) :
    ∃ w t, LocalTE h r O w t ∧ T=putConstant co t := by
  letI : CharZero (ResidueField O) := co.characteristic
  have sq : v^2=putConstant co (-(m.a:ℂ)*m.b) := by
    rw [neg_mul,map_neg]
    exact s.base.sq
  obtain ⟨w,rfl⟩ := FastGe.pick co v _ sq
  have tt : T^2 = putConstant co
      ((-(m.b:ℂ)*((m.a:ℂ)*r.p₂ 0-(m.b:ℂ)*r.p₂ 2-r.p₂ 1*w)-2*w^2)/(6*w^2)) := by
    simp only [map_div₀,map_sub,map_pow,map_mul,map_neg,map_ofNat]
    apply (eq_div_iff (mul_ne_zero (by norm_num) (pow_ne_zero 2 s.base.nw))).mpr
    have ev := s.even
    dsimp only at ev
    linear_combination ev
  obtain ⟨t,rfl⟩ := FastGe.pick co T _ tt
  refine ⟨w,t,⟨co,s,fun h=>nt (by rw [h,map_zero]),fun z=>s.base.nw (by rw [z,map_zero]),?_⟩,rfl⟩
  apply (putConstant co).injective
  rw [map_pow]
  exact sq

theorem diagonal (rows : FieldRows h r) {co : ConstantsIn O} {v T : ResidueField O}
    (s : Equal0v.Stationary h r O co v v T) (nt : T≠0) :
    r.p₂ 1=0 ∧ Label0z.D m r=0 := by
  obtain ⟨w,t,l,rt⟩ := lifted s nt
  obtain ⟨e,he⟩ : ∃ e : ℝ, t^2=(e:ℂ) := by
    refine ⟨(t^2).re,?_⟩
    apply Complex.ext
    · rw [Complex.ofReal_re]
    rw [Complex.ofReal_im]
    exact l.real rows
  exact conclude s 1 e (by rw [Complex.ofReal_one,map_one,one_mul]) (by rw [rt,←map_pow,he])

theorem labels (r : Remaining) (rows : FieldRows h r) (modes : Fast0w.Modes h r)
    (co : ConstantsIn O) (out : k h∉O) (ix : X h∈O) :
    r.p₂ 1=0 ∧ Label0z.D m r=0 := by
  letI : CharZero (ResidueField O) := co.characteristic
  obtain ⟨v,x,t,s,_,md⟩ := modes O co out ix
  have nv := s.base.nw
  rcases md with ⟨rfl,_,hx|hx⟩|⟨nt,hx|⟨hy,hx|hx⟩⟩
  · exact conclude s 1 0 (by norm_num; exact hx) (by norm_num)
  · apply conclude s (1/2) 0 _ (by norm_num)
    norm_num [map_ofNat]
    linear_combination hx/2
  · subst x
    exact diagonal rows s nt
  · apply conclude s (7/16) (1/32)
    · norm_num [map_ofNat]
      linear_combination hx/16
    norm_num [map_ofNat]
    apply mul_right_cancel₀ nv
    linear_combination hy/2-9*hx/32
  · apply conclude s (2/3) (-1)
    · norm_num [map_ofNat]
      linear_combination hx/3
    norm_num [map_ofNat]
    apply mul_right_cancel₀ nv
    linear_combination hy/2-3*hx/2

theorem vanish (r : Remaining) (rows : FieldRows h r) (modes : Fast0w.Modes h r)
    (co : ConstantsIn O) (out : k h∉O) (ix : X h∈O) :
    forceW0m m r=0 := by
  obtain ⟨p,d⟩ := labels r rows modes co out ix
  exact CommonTC.vanish r p d

theorem allWeak (r : Remaining) (rows : FieldRows h r) (ends : EndsW0j h)
    (modes : Fast0w.Modes h r) (e : ∃ O, JointPoleW0l h O) :
    Bound0y.tag m r= -31/2 ∧ forceW0m m r≠0 ∧
    ∀ O : ValuationSubring K, ∀ co : ConstantsIn O, k h∉O → CommonTC.Weak h r O co := by
  obtain ⟨x,f,all⟩ := CommonTC.test r rows ends modes e
  refine ⟨x,f,?_⟩
  intro O co out
  exact (all O co out).resolve_right (fun w => f (vanish r rows modes co out w.1))

end CommonTE
end QSR.Integration.Ord.AxisField.Lower
