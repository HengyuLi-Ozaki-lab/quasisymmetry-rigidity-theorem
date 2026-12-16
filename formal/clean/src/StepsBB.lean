import SolveBB
import OctBBB
import OctCBB
import OctFBB
import OctDBB
import OctEBB
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.OriginAS
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack First2x First2z Force2aa
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 180000000
set_option maxRecDepth 85000
attribute [local instance] czW1f

open OriginAG
set_option maxHeartbeats 6200000000
set_option maxRecDepth 255000
variable {Ω : Set QSR.LocalJet.V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {η R : K}
variable {σ : ℕ → K}


structure OctSolution (O : ValuationSubring K) (R : K) (σ : ℕ → K) : Prop where
  cm : Tiny134 O (R^4) (gap8M.eval σ)
  cy : Tiny134 O (R^4) (gap8Y.eval σ)
  cq : Tiny134 O (R^4) (gap8Q.eval σ)
  b : Tiny134 O (R^4) (octB.eval σ)
  c : Tiny134 O (R^4) (octC.eval σ)
  f : Tiny134 O (R^4) (octF.eval σ)
  d : Tiny134 O (R^4) (octD.eval σ)
  e : Tiny134 O (R^4) (octE.eval σ)


theorem derivativeBB {p : Form65} {z : K}
    (l : DeepMotion h O η σ) (g : Tangent69 h O η)
    (ok : goodAS p=true) (x : Tiny134 O z (p.eval σ)) :
    Tiny134 O z ((D6 p).eval σ) := by
  have d := x.rate g one_ne_zero (show Reduces O (η/η) 1 from by rw[div_self g.ne];exact Reduces.one O)
    (prefixMem l.old.inside ok)
  rw [diff_specAS l.drive _ ok] at d
  exact d

theorem cutGiven {p m y out f k : Form65} {z : K} (co : ConstantsIn O)
    (mem : ∀ i, σ i∈O)
    (j : ℤ) (nz : j≠0)
    (cm : Tiny134 O z (m.eval σ)) (cy : Tiny134 O z (y.eval σ))
    (base : Tiny134 O z (p.eval σ))
    (test : Tiny134 O z ((subHW1j (subHW1j (subHW1j (.mul (.lit j) p)
      (.mul f m)) (.mul k y)) (.mul (.lit j) out)).eval σ)) :
    Tiny134 O z (out.eval σ) := by
  simp only [subHW1j_eval,mul_evalHW1j,lit_evalHW1j] at test
  have e := (((base.num j).sub (cm.mul (member131 mem f))).sub
    (cy.mul (member131 mem k))).right140 test
  exact e.unit138 co j nz

theorem shiftBB {p : Form65} {z : K}
    (l : DeepMotion h O η σ) (g : Tangent69 h O η)
    (ok : goodAS p=true) (x : Tiny134 O z (p.eval σ)) (n : ℤ) :
    Tiny134 O z ((subHW1j (D6 p) (.mul (.lit n) p)).eval σ) := by
  rw [subHW1j_eval,mul_evalHW1j,lit_evalHW1j]
  exact (derivativeBB l g ok x).sub (x.num n)

theorem check8AtSquare {p : Form65} (c : Stage O R σ) (b : OctBounds O R σ)
    (u : ∀ {ρ : K}, CutBB.At O σ ρ → Tiny134 O ((ρ^2)^4) (p.eval σ)) :
    Tiny134 O (R^4) (p.eval σ) := by
  obtain ⟨ρ,rfl,nr,sr⟩ := b.square
  exact u (CutBB.frame_at (squareFrame c nr sr))

theorem check8Ord {p : Form65} (c : Stage O R σ)
    (u : check wt 9 0 4 p=true) : Tiny134 O (R^4) (p.eval σ) := by
  have t := c.frame.sound u
  rwa [pow_zero,one_mul] at t

end QSR.Integration.Ord.AxisField.Lower.OriginAS
