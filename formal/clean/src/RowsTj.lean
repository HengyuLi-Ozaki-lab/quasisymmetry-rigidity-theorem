import FeedTj
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.FractionTj
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Time0s Time0t EndW0r FaceZ PackT Spectrum0x FastGe
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 24000000
set_option maxRecDepth 70000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K}

variable {w t : ℂ} {r : Remaining}

theorem fixedFrac (s : FreeTb h r O w t) (g : Position h O w w t)
    (e : g.θ=0) (z : g.S=0) : Fixed (g.σ r) tb_frac := by
  obtain ⟨b,p⟩ := s.parameters
  intro j
  unfold tb_frac
  split_ifs <;> first | rfl | subst j
  · change ((0:ℕ):ℂ)=g.θ
    rw [e,Nat.cast_zero]
  · change ((0:ℕ):ℂ)=g.S
    rw [z,Nat.cast_zero]
  · rfl
  · change ((6:ℕ):ℂ)*t^2+((2:ℕ):ℂ)-w^2*r.p₂ 2/(m.a:ℂ)^2+w*(r.p₂ 1:ℂ)/m.a=(r.p₂ 0:ℂ)
    simpa only [Nat.cast_ofNat] using p.symm
  · exact b.symm

theorem projectR (r : Remaining) (g : Position h O w w t) (nw : w ≠ 0)
    (ok : Fixed (g.σ r) tb_frac) (tiny : k h^2*source h r rowR∈O) :
    (((((((-4) * (m.a:ℂ)) * w) * ((4 * (t ^ 2)) + 1)) * (g.d - 3)) * g.U) + ((((((8 * (m.a:ℂ)) * t) * (w ^ 2)) * (g.d - 3)) * ((2 * g.d) - 3)) * g.T)) = 0 := by
  have r0 := g.zero r nw ok rowR tiny
  have z := inferred (g.nz r nw) r0 exprFloatR checkFloatR
  change (((((((-((4:ℕ):ℂ)) * (m.a:ℂ)) * w) * ((((4:ℕ):ℂ) * (t ^ 2)) + ((1:ℕ):ℂ))) * (g.d - ((3:ℕ):ℂ))) * g.U) + ((((((((8:ℕ):ℂ) * (m.a:ℂ)) * t) * (w ^ 2)) * (g.d - ((3:ℕ):ℂ))) * ((((2:ℕ):ℂ) * g.d) - ((3:ℕ):ℂ))) * g.T)) = 0 at z
  simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one] using z

theorem projectH (r : Remaining) (g : Position h O w w t) (nw : w ≠ 0)
    (ok : Fixed (g.σ r) tb_frac) (tiny : k h^2*source h r rowH∈O) :
    ((4 * ((m.a:ℂ) ^ 2)) * ((((t * w) * (((((8 * (t ^ 2)) * g.d) + (2 * (t ^ 2))) - g.d) + 5)) * g.U) - ((((w ^ 2) * g.d) * (((((8 * (t ^ 2)) * g.d) - (10 * (t ^ 2))) + g.d) - 1)) * g.T))) = 0 := by
  have r0 := g.zero r nw ok rowH tiny
  have z := inferred (g.nz r nw) r0 exprFloatH checkFloatH
  change ((((4:ℕ):ℂ) * ((m.a:ℂ) ^ 2)) * ((((t * w) * (((((((8:ℕ):ℂ) * (t ^ 2)) * g.d) + (((2:ℕ):ℂ) * (t ^ 2))) - g.d) + ((5:ℕ):ℂ))) * g.U) - ((((w ^ 2) * g.d) * (((((((8:ℕ):ℂ) * (t ^ 2)) * g.d) - (((10:ℕ):ℂ) * (t ^ 2))) + g.d) - ((1:ℕ):ℂ))) * g.T))) = 0 at z
  simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one] using z

theorem projectJ (r : Remaining) (g : Position h O w w t) (nw : w ≠ 0)
    (ok : Fixed (g.σ r) tb_frac) (tiny : k h^2*source h r rowJ∈O) :
    ((((((24 * ((m.a:ℂ) ^ 2)) * w) * ((((((16 * ((t ^ 2) ^ 2)) * g.d) - (388 * ((t ^ 2) ^ 2))) + ((22 * (t ^ 2)) * g.d)) - (150 * (t ^ 2))) + 1)) * g.U) + (((((48 * ((m.a:ℂ) ^ 2)) * t) * (w ^ 2)) * ((((((166 * (t ^ 2)) * g.d) - (256 * (t ^ 2))) + (g.d ^ 2)) + g.d) - 13)) * g.T)) + (((36 * w) * ((((((m.a:ℂ) * (m.lam:ℂ)) * (w ^ 2)) + (((m.a:ℂ) * (r.p₂ 1:ℂ)) * w)) - ((2 * (r.p₂ 2:ℂ)) * (w ^ 2))) - (((48 * (t ^ 2)) - 6) * ((m.a:ℂ) ^ 2)))) * ((((((-4) * (t ^ 2)) * g.U) - g.U) + ((((4 * g.T) * t) * w) * g.d)) - (((6 * g.T) * t) * w)))) = 0 := by
  have r0 := g.zero r nw ok rowJ tiny
  have z := inferred (g.nz r nw) r0 exprFloatJ checkFloatJ
  change ((((((((24:ℕ):ℂ) * ((m.a:ℂ) ^ 2)) * w) * ((((((((16:ℕ):ℂ) * ((t ^ 2) ^ 2)) * g.d) - (((388:ℕ):ℂ) * ((t ^ 2) ^ 2))) + ((((22:ℕ):ℂ) * (t ^ 2)) * g.d)) - (((150:ℕ):ℂ) * (t ^ 2))) + ((1:ℕ):ℂ))) * g.U) + (((((((48:ℕ):ℂ) * ((m.a:ℂ) ^ 2)) * t) * (w ^ 2)) * ((((((((166:ℕ):ℂ) * (t ^ 2)) * g.d) - (((256:ℕ):ℂ) * (t ^ 2))) + (g.d ^ 2)) + g.d) - ((13:ℕ):ℂ))) * g.T)) + (((((36:ℕ):ℂ) * w) * ((((((m.a:ℂ) * (m.lam:ℂ)) * (w ^ 2)) + (((m.a:ℂ) * (r.p₂ 1:ℂ)) * w)) - ((((2:ℕ):ℂ) * (r.p₂ 2:ℂ)) * (w ^ 2))) - (((((48:ℕ):ℂ) * (t ^ 2)) - ((6:ℕ):ℂ)) * ((m.a:ℂ) ^ 2)))) * ((((((-((4:ℕ):ℂ)) * (t ^ 2)) * g.U) - g.U) + ((((((4:ℕ):ℂ) * g.T) * t) * w) * g.d)) - (((((6:ℕ):ℂ) * g.T) * t) * w)))) = 0 at z
  simpa only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one] using z


end QSR.Integration.Ord.AxisField.Lower.FractionTj
