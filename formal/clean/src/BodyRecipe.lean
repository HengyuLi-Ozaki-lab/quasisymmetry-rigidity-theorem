import BodyMeasured
noncomputable section
namespace QSR.Integration.Ord.Lead.Perm.Body
open QSR.Target QSR.LocalJet QSR.Projection.Gauged

def keyValue (c M t P : ℝ) := M*P/c + M*t/c^2 + 2*t^2/c + 6*t

structure Data3 (p : AtPoint) (q : Cubic.Params) (w : Params ℝ ℝ) : Prop where
  a : w.a = -p.c
  b : w.b = -1/p.c
  lam : w.lam = 2*p.t
  key : w.K₀ = keyValue p.c p.M p.t q.p
  n2 : w.n₂ = q.n
  p0 : w.p₂ 0 = q.p
  p1 : w.p₂ 1 = 0
  p2 : w.p₂ 2 = p.c^2*(q.p-2)
  m0 : w.m₂ 0 = q.a
  m1 : w.m₂ 1 = q.b
  m2 : w.m₂ 2 = q.d
  f0 : w.f₃ 0 = q.A
  f1 : w.f₃ 1 = q.B
  f2 : w.f₃ 2 = q.C
  f3 : w.f₃ 3 = q.D

theorem data3 {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
    (h : Ready u m) (pin : Pivot.PinneyCase m) (r : Remaining) (e : Normal m r) (s : ℝ) :
    Data3 (atTime h pin s) (profile m r) (normalized m r) :=
  ⟨rfl,rfl,rfl,e.2.2,rfl,(normalized_p₂ m r).1,(normalized_p₂ m r).2.1.trans e.1,
    (normalized_p₂ m r).2.2.trans e.2.1,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

def flow3 (p : AtPoint) (F D : Jets) : Jets := fun n j =>
  if n = 0 then (if j = 0 then eT else 0) else p.conn (F n j) (D n j)

def rad3 (p : AtPoint) (w : Params ℝ ℝ) (l : Fin 5 → ℝ) (F D : Jets) (j : ℕ) :=
  conv p.metric (num p w l F (flow3 p F D)) (radial F) 3 j -
  conv (· * ·) (mass w l) (radialTarget w) 3 j

def pair3 (p : AtPoint) (w : Params ℝ ℝ) (l : Fin 5 → ℝ) (F D : Jets) (j : ℕ) :=
  conv p.metric (num p w l F (flow3 p F D)) (flow3 p F D) 3 j -
  conv (· * ·) (mass w l) (strengthPair w) 3 j

def vol3 (p : AtPoint) (w : Params ℝ ℝ) (l : Fin 5 → ℝ) (F D : Jets) (j : ℕ) :=
  conv dot (flow3 p F D) (conv cross (dX F) (dY F)) 2 j - mass w l 2 j

end QSR.Integration.Ord.Lead.Perm.Body
