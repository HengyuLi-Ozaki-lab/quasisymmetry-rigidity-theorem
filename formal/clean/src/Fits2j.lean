import Slots2j
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 650000000
set_option maxRecDepth 190000
attribute [local instance] czW1f

variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {η : K}

structure Fits2j (h : Ready u m) (O : ValuationSubring K) (r : Remaining)
    (η : K) (σ : ℕ → K) : Prop where
  side : Side138 O σ
  at9 : σ 9 = η
  a : σ 2 = realInclusion m.a
  b : σ 3 = realInclusion m.b
  lam : σ 4 = realInclusion m.lam
  w : σ 1 = W h
  t : σ 14 = η*k h^2
  c5 : σ 5 = realInclusion r.K₀
  c6 : σ 6 = realInclusion (r.p₂ 0)
  c7 : σ 7 = realInclusion (r.p₂ 1)
  c8 : σ 8 = realInclusion (r.p₂ 2)
  x0 : x0Form2j.eval σ = η^1*((x2g h))
  x1 : x1Form2j.eval σ = η^2*(δ (x2g h))
  x2 : x2Form2j.eval σ = η^3*(δ (δ (x2g h)))
  x3 : x3Form2j.eval σ = η^4*(δ (δ (δ (x2g h))))
  v0 : v0Form2j.eval σ = η^1*((y2g h))
  v1 : v1Form2j.eval σ = η^2*(δ (y2g h))
  v2 : v2Form2j.eval σ = η^3*(δ (δ (y2g h)))
  v3 : v3Form2j.eval σ = η^4*(δ (δ (δ (y2g h))))

theorem strip2j {O : ValuationSubring K} {η q l c : K} (ne : η ≠ 0)
    (t : Tiny134 O (η^2) q) (u : Tiny134 O (η^2) (q-η*(l+η*c))) :
    Tiny134 O η (l+η*c) := by
  have v := t.sub u
  rw [sub_sub_cancel] at v
  unfold Tiny134 at v ⊢
  rwa [sq,mul_div_mul_left _ _ ne] at v

end QSR.Integration.Ord.AxisField.Lower
