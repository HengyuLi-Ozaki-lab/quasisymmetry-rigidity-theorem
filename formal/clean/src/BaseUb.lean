import DefsTT
import TerminalUa
import LabelTf
import Constraint0Hb
import Constraint1Hb
import Grid0av
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.SlowUb
open QSR.Target QSR.LocalJet Third Labels0au.NormalizeHb CommonTP SlowUa Taylor0av
set_option maxHeartbeats 60000000
set_option maxRecDepth 130000
variable {Ω : Set V} {B : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ} {r : Remaining}
variable {H J L X D M N F₂ A₀ A₂ R : ℝ}

theorem pre (s : Static0z.Static m r) (e : Bound0y.diff m r=1)
    (hX : Bound0y.tag m r=X) (hL : m.b*m.lam=L) :
    CommonTT.Labels (consts m r) X (m.b*r.K₀) L
      (m.b*r.f₃ 2/m.a-4*(m.b*r.m₂ 2/m.a)) (m.a*m.b^3) (m.b^2*r.n₂) := by
  obtain ⟨a,d,⟨_,f,p⟩|⟨t,_⟩⟩ := s
  · delta Bound0y.diff at e
    have v : 4*r.p₂ 0 - 2*m.b*r.p₂ 2/m.a - m.b*m.lam=X := hX
    have k : m.b*r.p₂ 2/m.a=(X-4+L)/2 := by linear_combination v/2-2*e+hL/2
    delta Label0z.M at p
    rw [hX,hL] at p
    have w : r.m₂ 0=(5-3*X/2-L+m.b*r.K₀-L)/2-m.b*r.m₂ 2/m.a := by
      linear_combination p/2-hL/2
    constructor
    · rfl
    · exact hL
    · change r.p₂ 0=_
      linear_combination e+k
    · exact a
    · exact k
    · exact w
    · change r.f₃ 0=(7-3*(m.b*r.K₀))/6+(m.b*r.f₃ 2/m.a-4*(m.b*r.m₂ 2/m.a))-2*(m.b*r.m₂ 2/m.a)+3*(5-3*X/2-L+m.b*r.K₀-L)/2
      delta Label0z.F at f
      linear_combination f/6+3*w
    · change r.f₃ 1=3*r.m₂ 1+m.b*r.f₃ 3/m.a
      delta Label0z.D at d
      linear_combination d
    · change m.b*r.f₃ 2/m.a=(m.b*r.f₃ 2/m.a-4*(m.b*r.m₂ 2/m.a))+4*(m.b*r.m₂ 2/m.a)
      ring
    · rfl
    · rfl
  rw [e] at t
  norm_num at t

theorem normalize (a : CommonTT.Labels (consts m r) X H L D M N)
    (s : D=F₂) (q : M=A₀) (o : N=R) :
    CommonTT.Labels (consts m r) X H L F₂ A₀ R := by rw [←s,←q,←o];exact a

theorem project0 (c : Constraint0 M H L R F₂ A₀ A₂ N J)
    (h : R=(X0-4+L0)/2) (l : L=L0)
    (p : A₀=(5-3*X0/2-L0+H-L0)/2-A₂) :
    F₂-4*A₂=D0 H J ∧ M=M0 J ∧ N=N0 H J := by
  obtain ⟨e,g,f⟩ := c
  rw [h,l] at e f g
  rw [p] at g
  have v : M=M0 J := by
    unfold X0 L0 at f
    unfold M0
    linear_combination f/12276
  refine ⟨?_,v,?_⟩
  · unfold X0 L0 at e
    unfold D0
    linear_combination e/144
  rw [v] at g
  unfold X0 L0 M0 at g
  unfold N0
  linear_combination g/576

theorem project1 (c : Constraint1 M H L R F₂ A₀ A₂ N J)
    (h : R=(X1-4+L1)/2) (l : L=L1)
    (p : A₀=(5-3*X1/2-L1+H-L1)/2-A₂) :
    F₂-4*A₂=D1 H J ∧ M=M1 J ∧ N=N1 H J := by
  obtain ⟨e,g,f⟩ := c
  rw [h,l] at e f g
  rw [p] at g
  have v : M=M1 J := by
    unfold X1 L1 at f
    unfold M1
    linear_combination -f/337946028
  refine ⟨?_,v,?_⟩
  · unfold X1 L1 at e
    unfold D1
    linear_combination e/9328
  rw [v] at g
  unfold X1 L1 M1 at g
  unfold N1
  linear_combination -g/131151680

end QSR.Integration.Ord.AxisField.Lower.SlowUb
