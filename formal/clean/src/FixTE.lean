import CenterTE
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


theorem LocalTE.fixed_early (s : LocalTE h r O w t) (g : Position h O w w t)
    (e : g.θ=0) (z : g.S=0) : Fixed (g.σ r) early := by
  intro j
  unfold early
  split_ifs <;> first | rfl | subst j
  · change ((0:ℕ):ℂ)=g.θ
    rw [e,Nat.cast_zero]
  · change ((0:ℕ):ℂ)=g.S
    rw [z,Nat.cast_zero]
  · rfl
  · exact s.parameters.1.symm

theorem LocalTE.fixed_one (s : LocalTE h r O w t) (g : Position h O w w t)
    (e : g.θ=1) (u : g.d=1) (z : g.S= -2*(m.a:ℂ)*t/w)
    (v : 2*g.T*w^2=m.lam*w^2-4*(m.a:ℂ)*t^2-2*g.U*t*w) :
    Fixed (g.σ r) atOne := by
  intro j
  unfold atOne
  split_ifs <;> first | rfl | subst j
  · change (m.lam:ℂ)/((2:ℕ):ℂ)-((2:ℕ):ℂ)*m.a*t^2/w^2-g.U*t/w=g.T
    have nw := s.nw
    rw [Nat.cast_ofNat]
    field_simp
    linear_combination -w*v
  · change ((1:ℕ):ℂ)=g.d
    rw [u,Nat.cast_one]
  · change ((1:ℕ):ℂ)=g.θ
    rw [e,Nat.cast_one]
  · change -((2:ℕ):ℂ)*m.a*t/w=g.S
    simpa only [Nat.cast_ofNat] using z.symm
  · change (m.a:ℂ)*(r.p₂ 0-((2:ℕ):ℂ)-((6:ℕ):ℂ)*t^2)/w+r.p₂ 2*w/m.a=(r.p₂ 1:ℂ)
    simpa only [Nat.cast_ofNat] using s.parameters.2.symm
  · rfl
  · exact s.parameters.1.symm

end CommonTE
end QSR.Integration.Ord.AxisField.Lower
