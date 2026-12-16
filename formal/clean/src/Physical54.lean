import Measure54
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 2400000
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}

open QSR.Projection QSR.Projection.Gauged
variable (h : Ready u m) (r : Remaining)

noncomputable def parameter54 (n : ℕ) : Coefficients h :=
  let c : ℝ → Coefficients h := fun x => ⟨_,(Coefficients h).algebraMap_mem (x:ℂ)⟩
  if n = 0 then ⟨_,(coeff_coords h).1⟩ else
  if n = 1 then ⟨_,(shear_first h (coeff_coords h).1 (coeff_coords h).2.1).1⟩ else
  if n = 2 then c m.a else
  if n = 3 then c m.b else
  if n = 4 then c m.lam else
  if n = 5 then c r.K₀ else
  if n = 6 then c (r.p₂ 0) else
  if n = 7 then c (r.p₂ 1) else
  if n = 8 then c (r.p₂ 2) else
  if n = 9 then c (r.m₂ 0) else
  if n = 10 then c (r.m₂ 1) else
  if n = 11 then c (r.m₂ 2) else
  if n = 12 then c (r.f₃ 0) else
  if n = 13 then c (r.f₃ 1) else
  if n = 14 then c (r.f₃ 2) else
  if n = 15 then c (r.f₃ 3) else
  if n = 16 then c r.n₂ else
  ⟨_,(coeff_coords h).2.2.2.1⟩

noncomputable def projectionH : K :=
  let c := domainParams h r
  let fr := frame c
  let g := completeLayers c
  let l := g.three (jet2 fr g)
  let P := curlRow fr g.two (jet2 fr g) 0 ()
  let Y := curlRow fr l (jet3 fr g) 2 ()
  let J := curlRow fr l (jet3 fr g) 0 ()
  let a := c.a
  let C := (4*(j h)^2*a*(k h)^4-2*a+3*c.b*(k h)^4-(k h)^2*c.lam)/(2*a*(k h)^2)
    + 7*δ (j h)*(k h)^2/(6*a) - j h*k h*δ (k h)/(3*a)
  (3*a^2*(k h)^2/8) * (J - (j h/a)*δ Y - C*δ (δ P))

theorem projection_zero (rows : FieldRows h r) : projectionH h r = 0 := by
  have hp := rows.1 ()
  have hy := rows.2.1 ()
  have hj := rows.2.2.1 ()
  unfold projectionH
  dsimp only
  rw [hj,hy,hp,map_zero,map_zero,mul_zero,mul_zero,sub_zero,sub_zero,mul_zero]

end QSR.Integration.Ord.AxisField.Lower
