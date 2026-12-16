import SiteGf
import RulesGf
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


variable {r : Remaining} {ρ E ξ : ℂ}
open Spectrum0x
theorem Spot.parameters (g : Spot h r O w x t ρ E ξ) :
    (m.b:ℂ)= -w^2/m.a ∧
    (r.p₂ 0:ℂ)=(5*ξ-22)/12-w^2*m.lam/(2*m.a) ∧
    (r.p₂ 1:ℂ)=0 ∧
    (r.p₂ 2:ℂ)= -((ξ-11)/3)*(m.a:ℂ)^2/w^2+m.a*m.lam/2 ∧
    (r.f₃ 1:ℂ)=3*r.m₂ 1-w^2*r.f₃ 3/(m.a:ℂ)^2 := by
  have na := Complex.ofReal_ne_zero.mpr m.a_ne
  have nb := Complex.ofReal_ne_zero.mpr (right_ne_zero_of_mul m.laws.elliptic.ne')
  have pa : (r.p₂ 0:ℂ)=(5*(ShearGd.datum m r:ℂ)-22)/12+(m.b:ℂ)*m.lam/2 := by
    have h0 : r.p₂ 0 = (5*ShearGd.datum m r-22)/12+m.b*m.lam/2 := by
      unfold ShearGd.datum
      rw [show 2*m.b*r.p₂ 2/m.a=2*(m.b*r.p₂ 2/m.a) by ring]
      exact g.pr.2.1
    exact_mod_cast h0
  have pb : (m.b:ℂ)*r.p₂ 2/m.a=((ShearGd.datum m r:ℂ)-11)/3+(m.b:ℂ)*m.lam/2 := by
    have h0 : m.b*r.p₂ 2/m.a = (ShearGd.datum m r-11)/3+m.b*m.lam/2 := by
      unfold ShearGd.datum
      rw [show 2*m.b*r.p₂ 2/m.a=2*(m.b*r.p₂ 2/m.a) by ring]
      exact g.pr.2.2
    exact_mod_cast h0
  rw [g.xi] at pa pb
  refine ⟨?_,?_,?_,?_,?_⟩
  · rw [g.sq];field_simp
  · rw [pa,g.sq];field_simp;ring
  · rw [show r.p₂ 1=0 from g.pr.1,Complex.ofReal_zero]
  · rw [g.sq]
    field_simp at pb ⊢
    linear_combination -(m.a:ℂ)*pb
  · have d : (r.f₃ 1:ℂ)-3*r.m₂ 1-(m.b:ℂ)/m.a*r.f₃ 3=0 := by
      have q := g.lab.1
      unfold Label0z.D at q
      exact_mod_cast q
    rw [g.sq]
    field_simp at d ⊢
    linear_combination (m.a:ℂ)*d

theorem Spot.norms (g : Spot h r O w x t ρ E ξ) :
    cf m r w=(mark m r:ℂ) ∧ cm m r w=(Label0z.M m r:ℂ) ∧
    cc m r w=(m.b:ℂ)*r.K₀ ∧ cl m w=(m.b:ℂ)*m.lam := by
  have na := Complex.ofReal_ne_zero.mpr m.a_ne
  unfold cf cm cc cl mark Label0z.F Label0z.M
  rw [g.sq]
  push_cast
  refine ⟨?_,?_,?_,?_⟩ <;> field_simp <;> ring

theorem Spot.constraint (g : Spot h r O w x t ρ E ξ) :
    40*cf m r w-24*cm m r w+ξ^2-128*ξ-620=0 := by
  have v : 40*mark m r-24*Label0z.M m r+(ShearGd.datum m r)^2-128*ShearGd.datum m r-620=0 := g.lab.2
  rw [g.norms.1,g.norms.2.1,←g.xi]
  exact_mod_cast v

theorem Spot.nonzero (g : Spot h r O w x t ρ E ξ) (a : Position h O w x t)
    (v : a.U≠0 ∨ a.T≠0) : cu a≠0 ∨ cv a≠0 := by
  have na := Complex.ofReal_ne_zero.mpr m.a_ne
  rcases v with v|v
  · exact .inl (div_ne_zero (mul_ne_zero (mul_ne_zero g.nt v) g.nw) na)
  · exact .inr (div_ne_zero (mul_ne_zero v (pow_ne_zero _ g.nw)) na)

end QSR.Integration.Ord.AxisField.Lower.FastGf
