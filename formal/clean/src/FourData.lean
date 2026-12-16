import Assembly9

noncomputable section
namespace QSR.Integration.Ord.Lead.Perm.Body.Four
open QSR.Projection.Gauged QSR.Target QSR.LocalJet
open QSR.PinCert

/-- Constants that occur in the quartic calculation. -/
structure High where
  B : ℝ
  b : ℝ
  d : ℝ
  h2 : ℝ
  j30 : ℝ
  j21 : ℝ
  j12 : ℝ
  j03 : ℝ
  f40 : ℝ
  f31 : ℝ
  f22 : ℝ
  f13 : ℝ
  f04 : ℝ

def High.free (z : High) (q : Free) : Free :=
  {q with B:=z.B, b:=z.b, d:=z.d, h2:=z.h2, j30:=z.j30, j12:=z.j12,
          f40:=z.f40, f22:=z.f22, f04:=z.f04}

def high (w : Params ℝ ℝ) : High :=
  ⟨w.f₃ 1,w.m₂ 1,w.m₂ 2,w.C₂,w.m₃ 0,w.m₃ 1,w.m₃ 2,w.m₃ 3,
    w.f₄ 0,w.f₄ 1,w.f₄ 2,w.f₄ 3,w.f₄ 4⟩

def small (c M t : ℝ) (z : High) : Cubic.Params :=
  ⟨Cubic.pressure c M t,Cubic.solA c M t z.d,z.B,Cubic.solC c M t z.d,
    c^2*(z.B-3*z.b),Cubic.sola c M t z.d,z.b,z.d,Cubic.soln c M t⟩

def Seven (c M t : ℝ) (z : High) : Prop :=
  ∀ q : Free, let f := z.free q
    num0 c M t f = 0 ∧ num1 c M t f = 0 ∧ num2 c M t f = 0 ∧ num3 c M t f = 0 ∧
    num4 c M t f = 0 ∧ num5 c M t f = 0 ∧ num6 c M t f = 0

end QSR.Integration.Ord.Lead.Perm.Body.Four
