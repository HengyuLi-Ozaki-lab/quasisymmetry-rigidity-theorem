import LabelsTC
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
namespace CommonTD
open FaceZ





open Label0z Bound0y
noncomputable def H2 (m : Mark Ω B Ψ) (r : Remaining) : ℝ :=
  let X := tag m r;
  -16*r.K₀*m.b-24*m.b*(r.p₂ 1)^2/m.a+12*m.b^2*(r.p₂ 2)^2/m.a^2-
  12*m.b^2*m.lam*(r.p₂ 2)/m.a-6*(X+8)*m.b*(r.p₂ 2)/m.a+
  3*m.b^2*m.lam^2+(3*X+16)*m.b*m.lam-48*r.f₃ 0+128*r.m₂ 0+
  3*X^2/2+16*X-40+48*m.b*(r.f₃ 2)/m.a-160*m.b*(r.m₂ 2)/m.a

theorem labels (m : Mark Ω B Ψ) (r : Remaining) :
    let ξ := tag m r
    let z := m.b*r.p₂ 2/m.a
    let t := m.b*m.lam
    H2 m r =
      -8*(6*Label0z.F m r+M m r+3*m.b*r.K₀)-24*m.b*(r.p₂ 1)^2/m.a+
      12*z^2-12*t*z-6*(ξ+8)*z+3*t^2+(3*ξ+24)*t+3*ξ^2/2+16*ξ-40 := by
  unfold H2 Label0z.F M
  dsimp only
  ring

theorem strong (r : Remaining) (pr : EndW0r.profile m r) (lab : Strong0aa.StrongLabels m r) :
    30*H2 m r=31*(tag m r)^2-988*tag m r+5200-384*M m r := by
  obtain ⟨hq,_,hz⟩ := pr
  change m.b*r.p₂ 2/m.a=(4*r.p₂ 0-2*(m.b*r.p₂ 2/m.a)-m.b*m.lam-11)/3+m.b*m.lam/2 at hz
  rw [show 2*(m.b*r.p₂ 2/m.a)=2*m.b*r.p₂ 2/m.a by ring] at hz
  change m.b*r.p₂ 2/m.a=(tag m r-11)/3+m.b*m.lam/2 at hz
  rw [labels,hq,hz]
  linear_combination -6*lab.2

theorem atStrong (r : Remaining) (rows : FieldRows h r) (ends : EndsW0j h)
    (co : ConstantsIn O) (s : Time0s.StrongEnd h O) :
    30*H2 m r=31*(tag m r)^2-988*tag m r+5200-384*M m r := by
  exact strong r (Time0s.physical_end r rows ends co s.1 s.2.1 s.2.2).2.1.1
    (Strong0aa.strong rows ends co s)

end CommonTD
end QSR.Integration.Ord.AxisField.Lower
