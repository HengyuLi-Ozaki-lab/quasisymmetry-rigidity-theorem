import FiveReal

/-! Reconstruct the fifth jet from a prescribed lower jet. Every candidate
passing the single mixed slot is compared to the *same* actual chart. -/
noncomputable section
namespace QSR.Integration.Ord.Lead.Perm.Body.Step
open QSR.Projection.Gauged QSR.Projection.Gauged.Taylor
open QSR.Target QSR.LocalJet

variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
  {h : Ready u m} {pin : Pivot.PinneyCase m} {r : Remaining} {l : Fin 5 → ℝ}
  {a : ℝ} {desired g : ℕ → ℝ} {X Y Z : ℝ → Jets}

def fifth (h : Ready u m) (pin : Pivot.PinneyCase m) (r : Remaining)
    (l : Fin 5 → ℝ) (a : ℝ) (desired g : ℕ → ℝ) (D : Jets3) : Jets3 :=
  extend 3 (atTime h pin) (chart5 (normalized m r) l g a desired) D.pos D.vel D.mag

def Vanish5 (h : Ready u m) (pin : Pivot.PinneyCase m) (r : Remaining)
    (l : Fin 5 → ℝ) (a : ℝ) (desired g : ℕ → ℝ) (D : Jets3) : Prop :=
  let J := fifth h pin r l a desired g D
  ∀ s j, j ≤ 4 → curl 3 (atTime h pin s) (J.pos s) (J.mag s) j =
    target4 (normalized m r) l a j

def Compare5 (h : Ready u m) (pin : Pivot.PinneyCase m) (r : Remaining)
    (l : Fin 5 → ℝ) (a : ℝ) (desired g : ℕ → ℝ) (D : Jets3) : Prop :=
  ∀ F V G, Trial 3 (atTime h pin) (chart5 (normalized m r) l g a desired) F V G →
    (∀ s n, n ≤ 4 → ∀ j, F s n j = D.pos s n j) →
    Agrees 3 (fifth h pin r l a desired g D) F V G ∧
    ∀ s j, j ≤ 4 → curl 3 (atTime h pin s) (F s) (G s) j =
      target4 (normalized m r) l a j

theorem FifthData.rebuild (t : FifthData h pin r l a desired g X Y Z)
    {D : Jets3} (e : Agrees 2 (fourth h pin r) D.pos D.vel D.mag) :
    Agrees 3 (fifth h pin r l a desired g D) X Y Z ∧ Vanish5 h pin r l a desired g D ∧
    Compare5 h pin r l a desired g D := by
  have low (s n) (hn : n ≤ 4) (j) :
      X s n j = D.pos s n j ∧ Y s n j = D.vel s n j ∧ Z s n j = D.mag s n j := by
    obtain ⟨x,y,z⟩ := t.2.2 s n hn j
    obtain ⟨p,q,b⟩ := e s n hn j
    exact ⟨x.symm.trans p,y.symm.trans q,z.symm.trans b⟩
  have k := recover_from_low t.1 low
  refine ⟨k,fun s j hj => (curl_agrees k s (atTime h pin s) j).trans (t.2.1 s j hj),?_⟩
  intro F V G check fit
  obtain ⟨up,eq⟩ := uniqueness t.1 check
    (fun s n hn j => (low s n hn j).1.trans (fit s n hn j).symm)
  refine ⟨?_,fun s j hj => (eq s j).symm.trans (t.2.1 s j hj)⟩
  intro s n hn j
  obtain ⟨x,y,z⟩ := k s n hn j
  obtain ⟨p,q,b⟩ := up s n hn j
  exact ⟨x.trans p,y.trans q,z.trans b⟩

/-- Gauge used by the polynomial calculation. The stored right side
in Step.Test is the radial contraction multiplied by the density. -/
def ray5 (w : Params ℝ ℝ) : Form := fun n j =>
  if n = 5 ∧ 1 ≤ j ∧ j ≤ 4 then curlTarget w 3 (j-1) / (5-(j:ℝ))
  else radialTarget w n j

def desired5 (w : Params ℝ ℝ) (l : Fin 5 → ℝ) : ℕ → ℝ :=
  conv (· * ·) (mass w l) (ray5 w) 5

end QSR.Integration.Ord.Lead.Perm.Body.Step
