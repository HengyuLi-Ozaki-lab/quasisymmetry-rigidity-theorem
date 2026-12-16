import CenterGe
import RulesGe

noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.FastGe
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Time0s Time0t EndW0r FaceZ PackT Spectrum0x
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 100000000
set_option maxRecDepth 85000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {w t : ℂ} {r : Remaining}

theorem Center.fixed_frac (s : Center h r O w t) (g : Position h O w w t)
    (e : g.θ=0) (z : g.S=0) : Fixed (g.σ r) rule_frac := by
  obtain ⟨b,p,q,d⟩ := s.parameters
  intro j
  unfold rule_frac
  split_ifs <;> first | rfl | subst j
  · change ((0:ℕ):ℂ)=g.θ
    rw [e,Nat.cast_zero]
  · change ((0:ℕ):ℂ)=g.S
    rw [z,Nat.cast_zero]
  · rfl
  · change ((30:ℕ):ℂ)*t^2-((1:ℕ):ℂ)-w^2*m.lam/(((2:ℕ):ℂ)*m.a)=(r.p₂ 0:ℂ)
    simpa only [Nat.cast_ofNat,Nat.cast_one] using p.symm
  · change ((0:ℕ):ℂ)=(r.p₂ 1:ℂ)
    rw [q,Nat.cast_zero]
  · change (((3:ℕ):ℂ)-((24:ℕ):ℂ)*t^2)*(m.a:ℂ)^2/w^2+m.a*m.lam/((2:ℕ):ℂ)=(r.p₂ 2:ℂ)
    simpa only [Nat.cast_ofNat] using d.symm
  · exact b.symm

theorem Center.fixed_whole (s : Center h r O w t) (g : Position h O w w t)
    (e : g.θ=1) (u : g.d=1) (z : g.S= -2*(m.a:ℂ)*t/w) :
    Fixed (g.σ r) rule_whole := by
  obtain ⟨b,p,q,d⟩ := s.parameters
  intro j
  unfold rule_whole
  split_ifs <;> first | rfl | subst j
  · change ((1:ℕ):ℂ)=g.d
    rw [u,Nat.cast_one]
  · change ((1:ℕ):ℂ)=g.θ
    rw [e,Nat.cast_one]
  · change -((2:ℕ):ℂ)*m.a*t/w=g.S
    simpa only [Nat.cast_ofNat] using z.symm
  · rfl
  · change ((30:ℕ):ℂ)*t^2-((1:ℕ):ℂ)-w^2*m.lam/(((2:ℕ):ℂ)*m.a)=(r.p₂ 0:ℂ)
    simpa only [Nat.cast_ofNat,Nat.cast_one] using p.symm
  · change ((0:ℕ):ℂ)=(r.p₂ 1:ℂ)
    rw [q,Nat.cast_zero]
  · change (((3:ℕ):ℂ)-((24:ℕ):ℂ)*t^2)*(m.a:ℂ)^2/w^2+m.a*m.lam/((2:ℕ):ℂ)=(r.p₂ 2:ℂ)
    simpa only [Nat.cast_ofNat] using d.symm
  · exact b.symm

end QSR.Integration.Ord.AxisField.Lower.FastGe
