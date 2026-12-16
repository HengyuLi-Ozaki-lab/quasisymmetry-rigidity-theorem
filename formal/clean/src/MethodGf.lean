import FeedGe
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.FastGf
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Time0s Time0t EndW0r FaceZ PackT FastGe
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 150000000
set_option maxRecDepth 120000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {w x t : ℂ}

noncomputable def revised (d : PackT.Data) (scale diff rem : Term55) : PackT.Data :=
  ((runCode scale).mul d).plus ((runCode diff).mul (runCode rem)).neg

theorem revised_zero {σ : ℕ → ℂ} {d : PackT.Data} (nz : basis σ≠0) (v : Correct σ 0 d)
    (scale diff rem : Term55) (e : FastGe.eval σ diff=0) :
    Correct σ 0 (revised d scale diff rem) := by
  have z := ((eval_spec σ nz scale).mul v).plus
    ((eval_spec σ nz diff).mul (eval_spec σ nz rem)).neg
  rw [e,mul_zero,zero_mul,neg_zero,add_zero] at z
  exact z

noncomputable def cf (m : Mark Ω B Ψ) (r : Remaining) (w : ℂ) :=
  6*(r.f₃ 0:ℂ)+6*r.f₃ 2*w^2/(m.a:ℂ)^2-18*r.m₂ 0-18*r.m₂ 2*w^2/(m.a:ℂ)^2-
    3*r.K₀*w^2/m.a

noncomputable def cm (m : Mark Ω B Ψ) (r : Remaining) (w : ℂ) :=
  2*(r.m₂ 0:ℂ)-2*r.m₂ 2*w^2/(m.a:ℂ)^2+((r.K₀:ℂ)-m.lam)*w^2/m.a

noncomputable def cc (m : Mark Ω B Ψ) (r : Remaining) (w : ℂ) := -(r.K₀:ℂ)*w^2/m.a
noncomputable def cl (m : Mark Ω B Ψ) (w : ℂ) := -(m.lam:ℂ)*w^2/m.a
noncomputable def cu (g : Position h O w x t) := t*g.U*w/m.a
noncomputable def cv (g : Position h O w x t) := g.T*w^2/m.a

end QSR.Integration.Ord.AxisField.Lower.FastGf
