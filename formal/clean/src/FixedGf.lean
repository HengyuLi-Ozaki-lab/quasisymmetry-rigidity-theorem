import LabelsGf

noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.FastGf
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Time0s Time0t EndW0r FaceZ PackT FastGe
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 960000000
set_option maxRecDepth 350000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {w x t : ℂ}

variable {r : Remaining}

abbrev Two (h : Ready u m) (r : Remaining) (O : ValuationSubring K) (w x t : ℂ) :=
  Spot h r O w x t (2/3) (-1) (-46)

theorem fixTwofrac (s : Two h r O w x t) (g : Position h O w x t)
    (e : g.θ=0) (z : g.S=0) : Fixed (g.σ r) ruleTwofrac := by
  obtain ⟨b,p,q,v,f⟩ := s.parameters
  intro j
  unfold ruleTwofrac
  split_ifs <;> first | rfl | subst j
  · change ((((3:ℕ):ℂ) * (r.m₂ 1:ℂ)) - (((w ^ 2) * (r.f₃ 3:ℂ)) / ((m.a:ℂ) ^ 2)))=(r.f₃ 1:ℂ)
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one] using (f).symm
  · change ((0:ℕ):ℂ)=g.θ
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one] using (e).symm
  · change ((0:ℕ):ℂ)=g.S
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one] using (z).symm
  · change ((((2:ℕ):ℂ) / ((3:ℕ):ℂ)) * w)=x
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one] using (s.scale).symm
  · change ((-((21:ℕ):ℂ)) - (((w ^ 2) * (m.lam:ℂ)) / (((2:ℕ):ℂ) * (m.a:ℂ))))=(r.p₂ 0:ℂ)
    rw [p]
    push_cast
    ring
  · change ((0:ℕ):ℂ)=(r.p₂ 1:ℂ)
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one] using (q).symm
  · change (((((19:ℕ):ℂ) * ((m.a:ℂ) ^ 2)) / (w ^ 2)) + (((m.a:ℂ) * (m.lam:ℂ)) / ((2:ℕ):ℂ)))=(r.p₂ 2:ℂ)
    rw [v]
    push_cast
    ring
  · change ((-(w ^ 2)) / (m.a:ℂ))=(m.b:ℂ)
    exact b.symm

theorem fixTwounit (s : Two h r O w x t) (g : Position h O w x t)
    (e : g.θ=1) (ds : g.d=2/3) (z : g.S= -2*(m.a:ℂ)*t/((2-(2/3))*w)) : Fixed (g.σ r) ruleTwounit := by
  obtain ⟨b,p,q,v,f⟩ := s.parameters
  intro j
  unfold ruleTwounit
  split_ifs <;> first | rfl | subst j
  · change ((((3:ℕ):ℂ) * (r.m₂ 1:ℂ)) - (((w ^ 2) * (r.f₃ 3:ℂ)) / ((m.a:ℂ) ^ 2)))=(r.f₃ 1:ℂ)
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one] using (f).symm
  · change (((2:ℕ):ℂ) / ((3:ℕ):ℂ))=g.d
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one] using (ds).symm
  · change ((1:ℕ):ℂ)=g.θ
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one] using (e).symm
  · change ((((-((2:ℕ):ℂ)) * (m.a:ℂ)) * t) / ((((2:ℕ):ℂ) - (((2:ℕ):ℂ) / ((3:ℕ):ℂ))) * w))=g.S
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one] using (z).symm
  · change ((((2:ℕ):ℂ) / ((3:ℕ):ℂ)) * w)=x
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one] using (s.scale).symm
  · change ((-((21:ℕ):ℂ)) - (((w ^ 2) * (m.lam:ℂ)) / (((2:ℕ):ℂ) * (m.a:ℂ))))=(r.p₂ 0:ℂ)
    rw [p]
    push_cast
    ring
  · change ((0:ℕ):ℂ)=(r.p₂ 1:ℂ)
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one] using (q).symm
  · change (((((19:ℕ):ℂ) * ((m.a:ℂ) ^ 2)) / (w ^ 2)) + (((m.a:ℂ) * (m.lam:ℂ)) / ((2:ℕ):ℂ)))=(r.p₂ 2:ℂ)
    rw [v]
    push_cast
    ring
  · change ((-(w ^ 2)) / (m.a:ℂ))=(m.b:ℂ)
    exact b.symm

abbrev Seven (h : Ready u m) (r : Remaining) (O : ValuationSubring K) (w x t : ℂ) :=
  Spot h r O w x t (7/16) (1/32) (-175/16)

theorem fixSevenfrac (s : Seven h r O w x t) (g : Position h O w x t)
    (e : g.θ=0) (z : g.S=0) : Fixed (g.σ r) ruleSevenfrac := by
  obtain ⟨b,p,q,v,f⟩ := s.parameters
  intro j
  unfold ruleSevenfrac
  split_ifs <;> first | rfl | subst j
  · change ((((3:ℕ):ℂ) * (r.m₂ 1:ℂ)) - (((w ^ 2) * (r.f₃ 3:ℂ)) / ((m.a:ℂ) ^ 2)))=(r.f₃ 1:ℂ)
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one] using (f).symm
  · change ((0:ℕ):ℂ)=g.θ
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one] using (e).symm
  · change ((0:ℕ):ℂ)=g.S
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one] using (z).symm
  · change ((((7:ℕ):ℂ) / ((16:ℕ):ℂ)) * w)=x
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one] using (s.scale).symm
  · change (((-((409:ℕ):ℂ)) / ((64:ℕ):ℂ)) - (((w ^ 2) * (m.lam:ℂ)) / (((2:ℕ):ℂ) * (m.a:ℂ))))=(r.p₂ 0:ℂ)
    rw [p]
    push_cast
    ring
  · change ((0:ℕ):ℂ)=(r.p₂ 1:ℂ)
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one] using (q).symm
  · change ((((((117:ℕ):ℂ) / ((16:ℕ):ℂ)) * ((m.a:ℂ) ^ 2)) / (w ^ 2)) + (((m.a:ℂ) * (m.lam:ℂ)) / ((2:ℕ):ℂ)))=(r.p₂ 2:ℂ)
    rw [v]
    push_cast
    ring
  · change ((-(w ^ 2)) / (m.a:ℂ))=(m.b:ℂ)
    exact b.symm

theorem fixSevenunit (s : Seven h r O w x t) (g : Position h O w x t)
    (e : g.θ=1) (ds : g.d=7/16) (z : g.S= -2*(m.a:ℂ)*t/((2-(7/16))*w)) : Fixed (g.σ r) ruleSevenunit := by
  obtain ⟨b,p,q,v,f⟩ := s.parameters
  intro j
  unfold ruleSevenunit
  split_ifs <;> first | rfl | subst j
  · change ((((3:ℕ):ℂ) * (r.m₂ 1:ℂ)) - (((w ^ 2) * (r.f₃ 3:ℂ)) / ((m.a:ℂ) ^ 2)))=(r.f₃ 1:ℂ)
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one] using (f).symm
  · change (((7:ℕ):ℂ) / ((16:ℕ):ℂ))=g.d
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one] using (ds).symm
  · change ((1:ℕ):ℂ)=g.θ
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one] using (e).symm
  · change ((((-((2:ℕ):ℂ)) * (m.a:ℂ)) * t) / ((((2:ℕ):ℂ) - (((7:ℕ):ℂ) / ((16:ℕ):ℂ))) * w))=g.S
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one] using (z).symm
  · change ((((7:ℕ):ℂ) / ((16:ℕ):ℂ)) * w)=x
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one] using (s.scale).symm
  · change (((-((409:ℕ):ℂ)) / ((64:ℕ):ℂ)) - (((w ^ 2) * (m.lam:ℂ)) / (((2:ℕ):ℂ) * (m.a:ℂ))))=(r.p₂ 0:ℂ)
    rw [p]
    push_cast
    ring
  · change ((0:ℕ):ℂ)=(r.p₂ 1:ℂ)
    simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one] using (q).symm
  · change ((((((117:ℕ):ℂ) / ((16:ℕ):ℂ)) * ((m.a:ℂ) ^ 2)) / (w ^ 2)) + (((m.a:ℂ) * (m.lam:ℂ)) / ((2:ℕ):ℂ)))=(r.p₂ 2:ℂ)
    rw [v]
    push_cast
    ring
  · change ((-(w ^ 2)) / (m.a:ℂ))=(m.b:ℂ)
    exact b.symm


end QSR.Integration.Ord.AxisField.Lower.FastGf
