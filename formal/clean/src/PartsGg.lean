import TruncateGg

noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.FastGg
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Time0s Time0t EndW0r FaceZ PackT FastGf
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 170000000
set_option maxRecDepth 145000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {co : ConstantsIn O}

variable {w x t : ℂ} {r : Remaining}

theorem constants (g : FastGf.Seven h r O w x t) (k0 : Chosen m r) :
    (m.b:ℂ)= -w^2/m.a ∧
    (m.lam:ℂ)=4800853970461*m.a/(242185917600*w^2) ∧
    (r.K₀:ℂ)=11579447152388107*m.a/(184061297376000*w^2) ∧
    (r.p₂ 0:ℂ)= -3948146364893/242185917600 ∧
    (r.p₂ 1:ℂ)=0 ∧
    (r.p₂ 2:ℂ)=8342823015361*(m.a:ℂ)^2/(484371835200*w^2) ∧
    (r.m₂ 0:ℂ)=4231012866028891/1963320505344000+r.m₂ 2*w^2/(m.a:ℂ)^2 ∧
    (r.f₃ 0:ℂ)=114594591749028803/2944980758016000+
      w^2*(-(r.f₃ 2:ℂ)+6*r.m₂ 2)/(m.a:ℂ)^2 ∧
    (r.f₃ 1:ℂ)=3*r.m₂ 1-w^2*r.f₃ 3/(m.a:ℂ)^2 := by
  have na := Complex.ofReal_ne_zero.mpr m.a_ne
  have nw := g.nw
  obtain ⟨b,p,q,d,f⟩ := g.parameters
  obtain ⟨F,M,L,C⟩ := k0
  obtain ⟨ff,mm,cc0,ll⟩ := g.norms
  rw [F,Complex.ofReal_div,Complex.ofReal_ofNat,Complex.ofReal_ofNat] at ff
  rw [M,Complex.ofReal_div,Complex.ofReal_ofNat,Complex.ofReal_ofNat] at mm
  rw [←Complex.ofReal_mul,C,Complex.ofReal_div,Complex.ofReal_neg,
    Complex.ofReal_ofNat,Complex.ofReal_ofNat] at cc0
  rw [←Complex.ofReal_mul,L,Complex.ofReal_div,Complex.ofReal_neg,
    Complex.ofReal_ofNat,Complex.ofReal_ofNat] at ll
  have cl0 : (m.lam:ℂ)=4800853970461*m.a/(242185917600*w^2) := by
    unfold cl at ll
    field_simp at ll ⊢
    linear_combination ll
  have ck0 : (r.K₀:ℂ)=11579447152388107*m.a/(184061297376000*w^2) := by
    unfold cc at cc0
    field_simp at cc0 ⊢
    linear_combination cc0
  unfold cl at ll
  unfold cc at cc0
  have m0 : (r.m₂ 0:ℂ)=4231012866028891/1963320505344000+r.m₂ 2*w^2/(m.a:ℂ)^2 := by
    unfold cm at mm
    linear_combination mm/2+cc0/2-ll/2
  refine ⟨b,cl0,ck0,?_,q,?_,m0,?_,f⟩
  · rw [p]
    linear_combination ll/2
  · rw [d]
    linear_combination (m.a:ℂ)*cl0/2
  · unfold cf at ff
    linear_combination ff/6-cc0/2+3*m0

end QSR.Integration.Ord.AxisField.Lower.FastGg
