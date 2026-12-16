import Assembly10

/-! Literal names of the six current, five density and one profile
parameters that are first available in the fifth reconstruction. -/
noncomputable section
namespace QSR.Integration.Ord.Lead.Perm.Body.FiveJet
open Four

structure Extra where
  k40 : ℝ
  k31 : ℝ
  k22 : ℝ
  k13 : ℝ
  k04 : ℝ
  g50 : ℝ
  g41 : ℝ
  g32 : ℝ
  g23 : ℝ
  g14 : ℝ
  g05 : ℝ
  n3 : ℝ

def extra (l : Fin 5 → ℝ) (g : ℕ → ℝ) (a : ℝ) : Extra :=
  ⟨l 0,l 1,l 2,l 3,l 4,g 0,g 1,g 2,g 3,g 4,g 5,a⟩

def Extra.partialFree (e : Extra) : PinCert.Free :=
  ⟨0,0,0,0,0,0,e.g14,e.g32,0,0,0,e.k04,e.k22,e.n3⟩

def witness (z : High) (e : Extra) : PinCert.Free := z.free e.partialFree

end QSR.Integration.Ord.Lead.Perm.Body.FiveJet
