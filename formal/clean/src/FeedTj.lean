import CodeTj
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.FractionTj
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Time0s Time0t EndW0r FaceZ PackT Spectrum0x FastGe
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 24000000
set_option maxRecDepth 70000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K}

variable {w x t : ℂ}

theorem fixedJet {σ : ℕ → ℂ} {τ : ℕ → Term55} (ok : Fixed σ τ)
    {p : Scale h O} {u : K} (n : basis σ ≠ 0) (a b : Term55)
    (z : p.Jet u (eval σ a) (eval σ b)) : Valid p σ u (encoded τ a b) := by
  apply terms n
  rwa [ok.subst,ok.subst]

theorem Position.feed (g : Position h O w x t) (r : Remaining) (nw : w ≠ 0) {τ : ℕ → Term55} (ok : Fixed (g.σ r) τ) (j : ℕ) :
    Valid g.p (g.σ r) (readW0q h r (coord j)) (atoms τ j) := by
  have n := g.nz r nw
  have f (v : ℕ) : Valid g.p (g.σ r) (c (g.σ r v)) (constTerm τ v) := by
    apply fixedJet ok n (.atom v) (.lit 0)
    change g.p.Jet _ (g.σ r v) ((0:ℕ):ℂ)
    rw [Nat.cast_zero]
    exact g.p.constant _
  have a (u : K) (p : Term55) (m : g.p.Jet u 0 (eval (g.σ r) p)) :
      Valid g.p (g.σ r) u (encoded τ (.lit 0) p) := by
    apply fixedJet ok n
    change g.p.Jet _ ((0:ℕ):ℂ) _
    rw [Nat.cast_zero];exact m
  have ex (d : ℕ) :
      Valid g.p (g.σ r) (δ^[d+1] (X h)) (termRate τ (d+1)) :=
    a _ (.mul (.pow (.neg (.mul (.atom 14) (.atom 2))) (d+1)) (.atom 12)) (g.normal d)
  have e0 := a _ (.atom 15) g.ek
  have v (j : ℕ) : eval (g.σ r) (vterm j) = Vj t x w g.d g.U g.T j := by
    induction j with
    | zero => rfl
    | succ j ih =>
      change (-(g.d*w)*eval (g.σ r) (vterm j)+
        (eval (g.σ r) (vterm j)*x+t*x^j*g.U))=_
      rw [ih]; rfl
  have ej (n0 : ℕ) : Valid g.p (g.σ r) (Tj h n0) (termJet τ n0) := by
    apply fixedJet ok n
    rw [v]
    exact g.torsion n0
  by_cases hj : j≤22
  · interval_cases j
    · exact e0
    · exact f 0
    · exact f 21
    · exact f 3
    · exact f 4
    · exact f 18
    · exact f 19
    · exact f 20
    · exact f 5
    · exact f 6
    · exact f 7
    · exact f 8
    · exact f 9
    · exact f 10
    · exact f 11
    · exact fixedJet ok n (.atom 2) (.atom 16) g.sw
    · exact fixedJet ok n (.atom 17) (.atom 12) g.vx
    · exact ex 0
    · exact ex 1
    · exact ex 2
    · exact ej 0
    · exact ej 1
    · exact ej 2
  unfold coord atoms
  split_ifs <;> first | omega | exact ej 3

theorem Position.zero (g : Position h O w x t) (r : Remaining) (nw : w ≠ 0) {τ : ℕ → Term55} (ok : Fixed (g.σ r) τ)
    (row : Expr68) (tiny : k h^2*source h r row∈O) :
    Correct (g.σ r) 0 (FastGe.Dual.expand (atoms τ) row).rate :=
  (evaluate r (atoms τ) (g.feed r nw ok) row).rate tiny


end QSR.Integration.Ord.AxisField.Lower.FractionTj
