import Assembly7
noncomputable section
namespace QSR.Integration.Ord.Lead.Perm.Body
open QSR.Target QSR.LocalJet QSR.Projection.Gauged

abbrev Triple := Vec ℝ
abbrev Jets := Series Triple
abbrev Form := Series ℝ

structure AtPoint where
  x : ℝ
  y : ℝ
  c : ℝ
  M : ℝ
  t : ℝ
  σ : ℝ
  f : ℝ
  hx : 0 < x
  hc : 0 < c
  hf : 0 < f
  hs : σ^2 = 1
  conic : y^2 = M*x^2 - (x^2)^2 - c^2

namespace AtPoint
variable (p : AtPoint)
def ρ := p.σ * p.f^2
def L (w : Triple) : Triple :=
  (w.1,w.2.1/p.x,p.σ*(p.x*w.2.2-p.y*w.2.1/(p.c*p.x)))
def back (w : Triple) : Triple :=
  (w.1,p.x*w.2.1,(p.σ*w.2.2+p.y*w.2.1/p.c)/p.x)
def metric (w z : Triple) :=
  w.1*z.1+(p.M-p.x^2)/p.c^2*w.2.1*z.2.1-
    p.y/p.c*(w.2.1*z.2.2+w.2.2*z.2.1)+p.x^2*w.2.2*z.2.2
def conn (w dw : Triple) : Triple :=
  (dw.1-w.2.1,
   dw.2.1-p.c*w.2.2+p.x^2*w.1+p.t*(p.y/p.c*w.2.1-p.x^2*w.2.2),
   dw.2.2+w.2.1/p.c+p.y/p.c*w.1+
      p.t*((p.M-p.x^2)/p.c^2*w.2.1-p.y/p.c*w.2.2))
def lift (a : ℝ) (F : Jets) : Jets := fun n i => scale (a*p.ρ^i) (p.L (F n i))
def lower (a : ℝ) (F : Jets) : Jets := fun n i => scale (a/p.ρ^i) (p.back (F n i))
def weight (a : ℝ) (q : Form) : Form := fun n i => a*p.ρ^i*q n i
def pull (a : ℝ) (q : Form) : Form := fun n i => a*q n i/p.ρ^i
def spin (F : Jets) : Jets := fun n i =>
  scale ((-1/p.c)*((i:ℝ)+1)) (F n (i+1)) -
    if i = 0 then 0 else scale ((-p.c)*((n:ℝ)+1-i)) (F n (i-1))
end AtPoint

variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}

def atTime (h : Ready u m) (pin : Pivot.PinneyCase m) (s : ℝ) : AtPoint where
  x := Pivot.k m (s/Pivot.f m)/Pivot.f m
  y := Pivot.Y m s
  c := Pivot.c m
  M := Pivot.M m
  t := Pivot.t₀ m
  σ := Pivot.orient m
  f := Pivot.f m
  hx := div_pos (Pivot.positive h _) (Pivot.scale_pos m)
  hc := pin.signs.1
  hf := Pivot.scale_pos m
  hs := (Pivot.scale_data m).1
  conic := by
    rw [div_pow]
    exact (pin.laws s).2.2.2.1

def idx (h : Ready u m) (s : ℝ) : m.interval :=
  ⟨s / Pivot.f m, by simp [Mark.interval,h.full]⟩

end QSR.Integration.Ord.Lead.Perm.Body
